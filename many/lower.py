"""Exact simultaneous prices on an admissible set of potential deletions."""

from domain import *
from proof import S, A, U, Q, arb, tab, batch, interval_table, round_trial


@lru_cache(None)
def matrix(k, contact, upper, pieces):
    # Truncated common-neighbor counts in the hull, smallest contact graph,
    # and largest contact graph respectively. Only the largest uses upper=2.
    assert 0 <= contact <= k <= 3 and 0 <= upper <= min(k, 2)
    a, c, b = [1 - Q(r, 1000) ** 2 / 2 for r in (1078, 900, 562)]

    def cs(n, x):
        return 2 * n * x * x / (1 + (n - 1) * b) - 1 if n else Q(-1)

    lo = max(cs(k, a), cs(contact, c))
    hi = 1 - Q((1160, 970, 903)[upper], 1000) ** 2 / 2
    v = interval_table(lo, hi, pieces, 24)
    assert (
        v.dtype == np.int64
        and v.shape == (25, pieces * 50)
        and np.max(np.abs(v)) <= 2 * tab
    )
    return v


def prepare(pieces):
    batch.extended_grid(900, 1078)
    for l, h in [(560, 900), (900, 1078)]:
        batch.tables(24, l, h)
    for k in range(4):
        for f in range(k + 1):
            for j in range(min(f, 2), min(k, 2) + 1):
                matrix(k, f, j, pieces)


def outside(z, t, g, pieces):
    assert S == 2**21 and tab == 2**25 and (g >= 0).sum() == 300

    def common(cond):
        adj = np.zeros((28, 28), np.int64)
        adj[I, J] = adj[J, I] = cond
        return (adj @ adj)[I, J]

    lo = common(t == 4)
    hi = common((t == 4) | (t == 5))
    assert (t >= 4).tolist() == (g < 0).tolist()
    total = 0
    sel = g >= 0
    buckets = np.column_stack(
        [np.minimum(g[sel], 3), np.minimum(lo[sel], 3), np.minimum(hi[sel], 2)]
    )
    types, which = np.unique(buckets, axis=0, return_inverse=True)
    for j, (k, c, a) in enumerate(types):
        W = z[sel][which == j]
        C = W // 1024
        table = matrix(int(k), int(c), int(a), pieces)
        assert int(np.max(np.abs(C).sum(1))) * (2 * tab + 1) < 2**63
        v = np.empty(len(C), np.int64)
        x, y, o = batch.pointers(C, table, v)
        assert C.shape[1] == table.shape[0]
        batch.lib.columns(x, y, len(C), C.shape[1], table.shape[1], o)
        v = ((v + np.minimum(C, 0).sum(1)) // 2**17) - ((W % 1024).sum(1) + 1) // 2
        total += sum(map(int, v))
    return total


def factors(x):
    assert (
        x.shape == (28 * 24 * 26 + 28 + 6 * 378 + 2,)
        and x.dtype == np.float64
        and np.max(np.abs(x)) < 10
    )
    F, h, B, jump, lam = round_trial(np.r_[x[:-380], x[-2:]], 24, 26)
    turns = np.rint(
        np.minimum(2.0, (np.sqrt(0.5) + 1.8 * x[-380:-2]) ** 2) * 16384
    ).astype(np.int64)
    return F, h, B, jump, lam, turns


def price(i, t, use, fx, tol=4, pieces=136, windows=None):
    g, E = descriptor(i)
    marks = np.flatnonzero(t >= 5)
    assert len(marks)
    F, h, B, jump, lam, turns = fx
    base, z, face, axis, ids, sg, out, n = kernel.parts(
        g, marks, F, h, B, turns, tol, windows=windows
    )
    u = U**2
    base = (
        int((base * u).lower().floor().unique_fmpz())
        + sum(map(int, out[:52]))
        + (outside(z, t, g, pieces) << 16)
    )
    assert A == U == 2**28
    fixed = set(np.flatnonzero(t[E] == 6))
    # For each possible deletion the two directed changes cancel jump and
    # sum to the required price, except for a common shift of -2*lam.
    shifts = {}
    for j, e in enumerate(marks):
        (idx,) = np.flatnonzero(E == e)
        sides = []
        for h0 in (2 * j, 2 * j + 1):
            f = face[h0]
            a = axis[h0]
            assert ids[f, a] == e
            v = (
                int(out[52 + h0])
                - int(out[f])
                + U * (int(sg[f, a]) * int(jump[e]) - int(lam))
            )
            sides.append((int(f), v))
        assert sg[face[2 * j], axis[2 * j]] + sg[face[2 * j + 1], axis[2 * j + 1]] == 0
        shifts[int(idx)] = sides
    covered = {f for e in fixed for f, q in shifts[e]}
    assert len(covered) == 2 * len(fixed)
    first = base + sum(q for e in fixed for f, q in shifts[e])
    result = {}
    for L, m in use.items():
        avail = [j for j in range(78) if m >> j & 1]
        assert not covered.intersection(f for e in avail for f, q in shifts[e])
        assert all(t[E[j]] == 5 for j in avail)
        w = [0] * 52
        for e in avail:
            for f, q in shifts[e]:
                w[f] = min(w[f], q)
        r = L - len(fixed)
        assert 0 <= r <= len(avail)
        bare = sorted(sum(q for f, q in shifts[e]) for e in avail)
        weighted = sorted(sum(q - w[f] for f, q in shifts[e]) for e in avail)
        y = (
            first
            + 2 * L * int(lam) * U
            + max(sum(bare[:r]), sum(w) + sum(weighted[:r]))
        )
        result[L] = (y * 10**9) // u
    return result, n
