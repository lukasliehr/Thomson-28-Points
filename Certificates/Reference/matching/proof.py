"""Simultaneous verification over all matchings of a range of sizes in the dual map."""

from pathlib import Path
import sys, time
from trial import np, labels, graphs, I, J, ROOT, HERE

sys.path.insert(0, str(ROOT / "single"))
import batch
from batch import U, A, S, arb, Q, tab, interval_table

if not __debug__:
    raise SystemExit("Keep assertions enabled.")


def round_trial(x, d=15, r=16):
    l = 28 * d * r
    if not (
        x.shape == (l + 28 + 5 * 378 + 2,)
        and np.all(np.isfinite(x))
        and np.max(np.abs(x)) < 10
    ):
        return None
    F = x[:l].reshape(28, d, r).transpose(1, 2, 0).copy()
    F[:, 0, :] *= 0.11
    h = x[l : l + 28] * 0.32
    B = x[l + 28 : -2].reshape(5, 378) * 0.7
    if (
        abs(F).max() > 1.9
        or abs(h).max() > 0.95
        or np.ptp(h) > 0.499
        or abs(B[:4]).max() > 3.9
    ):
        return None
    jump = x[l + 28 : -2].reshape(5, 378)[4] * 0.075
    lam = 0.012 * (x[-2] ** 2 - x[-1] ** 2)
    return (
        np.rint(F * S).astype(np.int32),
        np.rint(h * A).astype(np.int64),
        np.rint(B[:4] * A).astype(np.int64),
        np.rint(jump * A).astype(np.int64),
        int(round(lam * A)),
    )


def outside(z, t, pieces, allowed=None):
    # For each nonedge use both the unrestricted hull intervals and
    # a linear lower bound in the number of lost contact incidences.
    a = 1 - Q(1078, 1000) ** 2 / 2
    b = 1 - Q(562, 1000) ** 2 / 2
    c = 1 - Q(900, 1000) ** 2 / 2
    assert S == 2**21 and tab == 2**25 and (t >= 0).sum() == 300
    edges = np.zeros((28, 28), np.int32)
    edges[I, J] = edges[J, I] = np.where(t < 0, 1 + np.arange(378), 0)
    # Work in units of 2^-40. All intermediate reductions after
    # Bernstein evaluation use Python integers.
    base = other = 0
    charge = [0] * 378
    if allowed is not None:
        contact = (edges > 0).astype(np.int32)
        es = np.array(sorted(allowed), np.int32)
        contact[I[es], J[es]] = contact[J[es], I[es]] = 0
        fixed = (contact @ contact)[I, J]

    def rate(C, offset, lo, hi):
        table = interval_table(lo, hi, pieces, z.shape[1] - 1)
        assert np.max(np.abs(table)) <= 2 * tab
        return (
            ((C @ table).min(1) + np.minimum(C, 0).sum(1)) // (1 << 17) - offset
        ).tolist()

    for k in sorted(set(int(x) for x in t if x >= 0)):
        sel = t == k
        W = z[sel]
        C = W // 1024
        assert int(np.max(np.abs(C).sum(1))) * (2 * tab + 1) < 2**63
        offset = ((W % 1024).sum(1) + 1) // 2
        upper = lambda h: (
            1 - Q(1160 if h == 0 else 970 if h == 1 else 903, 1000) ** 2 / 2
        )
        lower = lambda h: 2 * h * c * c / (1 + (h - 1) * b) - 1
        lo = Q(-1) if not k else 2 * k * a * a / (1 + (k - 1) * b) - 1
        if allowed is not None:
            for f in range(k + 1):
                take = fixed[sel] == f
                if not take.any():
                    continue
                basic = rate(C[take], offset[take], max(lo, lower(f)), upper(k))
                base += sum(basic)
            assert max(fixed[sel]) <= k
            other = base
            continue
        basic = rate(C, offset, lo, upper(k))
        base += sum(basic)
        if not k:
            other += sum(basic)
            continue
        prices = []
        for m in range(2 * k + 1):
            L = Q((2 * k - m) * c + m * a) ** 2 / (2 * k * (1 + (k - 1) * b)) - 1
            L = max(L, lower(max(k - m, 0)))
            prices.append(rate(C, offset, L, upper(k - (m + 1) // 2)))
        for j, (u, v) in enumerate(zip(I[sel], J[sel], strict=True)):
            w = [row[j] for row in prices]
            s = min(0, min((p - w[0]) // i for i, p in enumerate(w[1:], 1)))
            other += w[0]
            paths = np.flatnonzero(edges[u] * edges[v] != 0)
            assert len(paths) == k
            for y in paths:
                charge[edges[u, y] - 1] += s
                charge[edges[v, y] - 1] += s
    return base, other, charge


def certify(g, coefs, turn=1, tol=40, pieces=80, root=None, allowed=None, linear=False):
    t = labels(g)
    marks = np.flatnonzero(t < 0)
    assert len(marks) == 78
    F, h, B, jump, lam = coefs
    from kernel import parts

    base, z, face, axis, ids, sg, out, leaves = parts(t, marks, F, h, B, turn, tol)
    outside_all, other, charge = outside(z, t, pieces, allowed)
    assert len(face) == 156 and len(out) == 208 and A == U
    forbidden = set()
    roots = set() if root is None else {int(m) for m in np.atleast_1d(root)}
    if roots:
        assert roots <= allowed <= set(marks)
        for e0 in roots:
            (u,) = np.flatnonzero(marks == e0)
            forbidden.update(face[2 * u : 2 * u + 2])
        assert len(forbidden) == 2 * len(roots)
    elif allowed is not None:
        assert set(allowed) <= set(marks)

    def free(i, e):
        return allowed is None or (
            e in allowed and not forbidden.intersection(face[2 * i : 2 * i + 2])
        )

    w = [0] * 52
    delta = []
    for i, e in enumerate(marks):
        q = 0
        for j in (2 * i, 2 * i + 1):
            k = face[j]
            assert ids[k, axis[j]] == e
            v = (
                int(out[52 + j])
                - int(out[k])
                + U * (int(sg[k, axis[j]]) * int(jump[e]) - lam)
            )
            if free(i, e):
                w[k] = min(w[k], v)
            q += v
        assert sg[face[2 * i], axis[2 * i]] + sg[face[2 * i + 1], axis[2 * i + 1]] == 0
        delta.append(q)
    regular = sum(map(int, out[:52]))
    base += Q(regular, U**2)
    if linear is not False:
        assert not roots
        assert allowed is None or allowed == set(marks)
        # Exact affine lower prices in billionths of one unit of energy.
        den = U * U
        scaled = 10**9
        q = int((base * scaled).lower().floor().unique_fmpz())
        results = []
        for offset, loss in [(outside_all, [0] * 378), (other, charge)]:
            v = [q + ((offset << 16) * scaled) // den]
            for i, cost in enumerate(delta):
                v.append(
                    ((cost + 2 * lam * U + (loss[marks[i]] << 16)) * scaled) // den
                )
            results.append(v)
        if linear is True:
            return results
        linear.extend(results)
    ans = [None] * 10
    for offset, loss in [(outside_all, [0] * 378), (other, charge)]:
        costs = []
        fixed = 0
        full = []
        for i, q in enumerate(delta):
            changed = q + (loss[marks[i]] << 16)
            if marks[i] in roots:
                fixed += changed
            if not free(i, marks[i]):
                continue
            full.append(changed)
            costs.append(changed - w[face[2 * i]] - w[face[2 * i + 1]])
        full.sort()
        costs.sort()
        for n in range(10):
            r = n - len(roots)
            if r < 0 or r > len(full):
                # Empty count in this particular cell.
                ans[n] = 0
                continue
            price = (
                fixed
                + max(sum(full[:r]), sum(w) + sum(costs[:r]))
                + 2 * n * lam * U
                + (offset << 16)
            )
            ans[n] = price if ans[n] is None else max(price, ans[n])
    ans = [base + Q(v, U**2) for v in ans]
    return ans, leaves


def tryone(i, rows, x, tol=40):
    cp = round_trial(x)
    start = time.monotonic()
    ans, leaves = certify(rows[i], cp, tol=tol)
    print(
        i,
        [round(float(v), 6) for v in ans],
        leaves,
        round(time.monotonic() - start, 3),
        flush=True,
    )


if __name__ == "__main__":
    dest = Path(sys.argv[1])
    rows = graphs()
    import kernel

    kernel.build(dest)
    for i in [*map(int, sys.argv[2:])] or [
        0,
        201,
        800,
        1020,
        2200,
        3200,
        3950,
        4050,
        4460,
        4698,
    ]:
        x = np.load(dest / f"t{i}.npy")
        tryone(i, rows, x)
