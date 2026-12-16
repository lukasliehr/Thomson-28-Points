"""Independent integer and Arb replay. Dual link prices on hull triangles with short and long edges."""

from pathlib import Path
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
import sys, time, json

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "link"))
sys.path.insert(0, str(HERE.parent / "incidence"))
from classes import allstars, link, windows, faces, profile
from boxes import (
    X,
    S,
    Q,
    U,
    G,
    u,
    v,
    z,
    arb,
    legs,
    positive,
    chord,
    boxes,
    alpha,
    lag,
    mu_bound,
    mu_table,
    T,
)
from count import angular

if not __debug__:
    raise SystemExit("Assertions required")


def verify(path, eps=(7, 110), verbose=False):
    start = time.monotonic()
    data = json.loads(Path(path).read_text())
    h, c, lam, tr, mu, ell, dual = (
        data[k] for k in ("h", "c", "lam", "tr", "mu", "ell", "dual")
    )
    # Optional independent antisymmetric transfers used only on long edges.
    psi = data.get("psi")
    if psi is not None:
        assert len(psi) == 6 and all(len(r) == 3 for r in psi)
        assert all(type(x) is int for x in sum(psi, []))
    pent = "phi" in data
    assert psi is None or not pent
    phi = data.get("phi", 0)
    assert type(phi) is int and len(eps) == 2 + pent
    assert all(
        type(x) is int for x in h + [c] + lam + sum(tr, []) + sum(mu, []) + [ell] + dual
    )
    assert len(lam) == 4 and max(lam) <= 0 and min(h) >= 0 and ell >= 0
    assert len(mu) == 10 and len(tr) == 6 and all(len(r) == 3 for r in tr + mu)
    stars = allstars()
    indices = sorted({link(d, s, i) for d, s in stars for i in range(len(s))})
    weights = dict(zip(indices, dual, strict=True))
    ok = faces(stars)
    value = [
        min(
            sum(weights[link(d, s, i)] for i in range(len(s)))
            for c0, s in stars
            if c0 == d
        )
        + int((2 * arb.pi() * lam[d]).lower().floor().unique_fmpz())
        for d in range(4)
    ]
    base = 300 * c - 14 * sum(h) - int(U * S)

    def margin(f, s, L, p=0):
        assert 0 <= p <= pent and L >= 2 * p
        lower = base + sum(k * t for k, t in zip(value, profile(f, s), strict=True))
        lower -= (52 - 2 * L + p) * eps[0] * (S // 10**6) + (2 * L - 2 * p) * (
            ell + eps[1] * (S // 10**6)
        )
        if p:
            lower -= p * (phi + eps[2] * (S // 10**6))
        return lower

    print(
        "table", path.name, "types", len(ok), "base", base, "vertex", value, flush=True
    )
    H = legs([0] + h) / S
    positive(1 - X * (H + Q(c, S)), Q(903, 1000), Q(2))
    positive((24 + H.derivative().derivative()) * X**3 - 2, u, z)
    pair = list(combinations_with_replacement(range(4), 2))
    polys = [tuple([0] * 3) for i in range(16)]
    for (a, b), row in zip(combinations(range(4), 2), tr, strict=True):
        polys[4 * a + b] = row
        polys[4 * b + a] = [-r for r in row]
    shift = [lag([0] * 3) for _ in range(16)]
    if psi is not None:
        for (i, j), row in zip(combinations(range(4), 2), psi, strict=True):
            shift[4 * i + j] = lag(row)
            shift[4 * j + i] = -lag(row)
    second = (
        max(abs(p.derivative().derivative()[0]) for p in shift) / S
        if psi is not None
        else Q(0)
    )
    mrows = [[Q(t, S) for t in row] for row in mu]
    turn = [mu_table(row) for row in mrows]
    curve = [max(mu_bound(row)) for row in mrows]
    transcurve = max(
        abs(2 * Q(b, S) + 6 * Q(c, S) * (r - Q(3, 4))) for a, b, c in tr for r in (u, z)
    )

    @lru_cache(None)
    def res(i):
        r = Q(chord(i), G)
        return int(((1 / r - H(r)) * S / 2).floor())

    @lru_cache(None)
    def transfer(i):
        # All transfer polynomials at this side, rounded upwards.
        t = chord(i) - 3 * G // 4
        return [
            (t * (a * G**2 + t * (b * G + t * c)) + G**3 - 1) // G**3
            for a, b, c in polys
        ]

    @lru_cache(None)
    def extended(i):
        base = transfer(i)
        if psi is None:
            return base
        r = Q(chord(i), G)
        return [v + int(y(r).ceil()) for v, y in zip(base, shift, strict=True)]

    groups = {}
    for face in ok:
        budget = sum(weights[w] for w in windows(face))

        def add(t, w):
            groups.setdefault((w, *(x // 4 for x in t)), []).append((*t, budget))

        add(face, 0)
        for t0 in set(face):
            rest = list(face)
            rest.remove(t0)
            add((t0, *rest), 1)
            if pent:
                add((*rest, t0), 2)
    # Verify each group. Sorting labels alone is insufficient to order equal-color sides,
    # so every permutation of the opposite labels on equal-color sides is included.
    leaves = 0
    for gi, ((w, a, b, d), patterns) in enumerate(groups.items()):
        pats = set()
        for i, j, k, cost in patterns:
            pats.add((i, j, k, cost))
            if w != 2 and b == d:
                pats.add((i, k, j, cost))
            if w != 1 and a == b:
                pats.add((j, i, k, cost))
                if not w and b == d:
                    pats.update([(k, i, j, cost), (k, j, i, cost), (j, k, i, cost)])
        pats = list(pats)
        edge = pair.index(tuple(sorted((b, d))))
        edge2 = pair.index(tuple(sorted((a, d))))
        beta = [Q(lam[i], S) for i in (a, b, d)]

        def bound(D):
            return (
                12
                + angular(beta, T(z) if w else T(v), D)
                + transcurve
                + (curve[edge] + second if w else 0)
                + (curve[edge2] if w == 2 else 0)
            )

        toll = [0, ell, phi][w] + eps[w] * (S // 10**6)

        @lru_cache(None)
        def floor(i, j, k):
            t0 = extended(i) if w else transfer(i)
            t1 = transfer(j)
            t2 = transfer(k)
            total = res(i) + res(j) + res(k) + toll
            if w:
                total += turn[edge](i, j, k)
            if w == 2:
                total += turn[edge2](j, k, i)
            total -= max(t0[x] + t1[y] + t2[t] + cost for x, y, t, cost in pats)
            total -= (
                lam[a] * alpha(i, min(j, k), max(j, k))
                + lam[b] * alpha(j, min(i, k), max(i, k))
                + lam[d] * alpha(k, min(i, j), max(i, j))
                + S
                - 1
            ) // S
            return total

        try:
            leaves += boxes(
                (int(w > 0), int(w == 2), 0),
                floor,
                bound,
                lambda i, j, k: (
                    (w == 1 or a != b or i >= j)
                    and (w == 2 or b != d or j >= k)
                    and (psi is None or chord(i) * 1000 < 1078 * G)
                ),
            )
        except AssertionError:
            print("failed group", w, a, b, d, flush=True)
            raise
        floor.cache_clear()
        if verbose and gi % 5 == 0:
            print(
                "group",
                gi,
                len(groups),
                w,
                a,
                b,
                d,
                len(pats),
                leaves,
                round(time.monotonic() - start, 1),
                flush=True,
            )
    print(
        "verified",
        len(groups),
        "groups",
        leaves,
        "leaves",
        round(time.monotonic() - start, 1),
        "s",
        flush=True,
    )
    return margin


def main():
    ordinary = verify(HERE / "one.json", eps=(7, 110))
    assert (
        min(
            ordinary(f, s, 1)
            for f in range(2, 6)
            for s in range(4, 8)
            if min(profile(f, s)) >= 0
        )
        > 0
    )
    print("One quadrilateral with at least two fours excludes n7>=4.", flush=True)
    if "--quad" in sys.argv:
        return
    inner = verify(HERE / "pent.json", eps=(65, 230, 300))
    outer = verify(HERE / "eight.json", eps=(19, 45, 130))
    assert (
        min(
            outer(f, s, L, 1)
            for f in range(2, 6)
            for s in range(4, 8)
            for L in range(2, 9)
            if min(profile(f, s)) >= 0
        )
        > 0
    )
    print("One pentagon with n8=0 and at least two fours excludes n7>=4.")

    def bound(f, s, L, p):
        return max(
            [b(f, s, L, p) for b in [inner, outer]]
            + ([ordinary(f, s, L)] if not p else [])
        )

    rows = [
        tuple(map(int, x.split()))
        for x in (HERE / "profiles.txt").read_text().splitlines()[1:]
    ]
    assert len(rows) == 818
    kept = [row for row in rows if row[2] or bound(row[0], row[1], row[3], row[4]) <= 0]
    assert len(kept) == 751 and len(set(t[:3] for t in kept)) == 65
    assert all(f < 2 or s < 4 or (L != 1 and p == 0) for f, s, c, L, p in kept)
    print(
        "Profiles after link tests",
        len(kept),
        "degree profiles",
        len(set(t[:3] for t in kept)),
    )
    text = "n4 n7 n8 L p\n" + "".join(" ".join(map(str, row)) + "\n" for row in kept)
    path = HERE / "link-profiles.txt"
    if "--write" in sys.argv:
        path.write_text(text)
    assert path.read_text() == text
    for p in (0, 1):
        for f in range(2, 6):
            for s in range(2, 7):
                if min(profile(f, s)) < 0:
                    continue
                k = [L for L in range(2 * p, 10 - p) if bound(f, s, L, p) > 0]
                if not k:
                    continue
                assert k == list(range(2 * p, max(k) + 1))
                print(
                    "pentagon",
                    p,
                    "fours",
                    f,
                    "sevens",
                    s,
                    "excluded through L",
                    max(k),
                    "margin",
                    round(bound(f, s, max(k), p) / S, 9),
                )


if __name__ == "__main__":
    main()
