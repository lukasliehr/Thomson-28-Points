"""One set of link weights for every degree profile, allowing both eights."""

from itertools import product, combinations_with_replacement
import sys, json
from pathlib import Path

HERE = Path(__file__).resolve().parent
if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def window(d, a, b):
    return (d, min(a, b), max(a, b))


def link(d, s, i):
    return window(d, 5 * s[i - 1] + s[(i + 1) % len(s)], 5 * s[i] + s[i - 2])


def windows(t):
    return [window(t[i] // 5, t[i - 1], t[i - 2]) for i in range(3)]


def words(d):
    k = d + 4
    for s in product(range(5), repeat=k):
        if s.count(4) + (d == 4) > 2:
            continue
        if sum(s) < 6 or sum(s) > 27 - k:
            continue
        if any(s[i] == 0 and (d == 0 or s[i - 1] == 0) for i in range(k)):
            continue
        if not d and s.count(1) > 2:
            continue
        if d == 1 and s.count(0) >= 2 and s.count(1):
            continue
        if d == 2 and s.count(0) >= 3 and s.count(1):
            continue
        if any(u[i:] + u[:i] < s for u in (s, s[::-1]) for i in range(k)):
            continue
        yield s


def setup(data):
    colors = [0, 0, 1, 1, 2]
    states = dict(
        zip(combinations_with_replacement(range(9), 3), data["face"], strict=True)
    )
    stars = [(d, s) for d in range(5) for s in words(d)]
    w = {link(d, s, i) for d, s in stars for i in range(len(s))}
    faces = {
        t: states[tuple(sorted(3 * colors[v // 5] + colors[v % 5] for v in t))]
        for t in combinations_with_replacement(range(25), 3)
        if all(u in w for u in windows(t))
    }
    assert (len(stars), len(w), len(faces)) == (13618, 1185, 1885)
    return stars, sorted(w), faces, [data["vertex"][i] for i in colors]


def degree(f, b, c):
    return [f, 12 - 2 * f + b + 2 * c, 16 + f - 2 * b - 3 * c, b, c]


def generate():
    import numpy as np
    from scipy.sparse import lil_matrix
    from scipy.optimize import linprog

    stars, w, faces, V = setup(json.loads((HERE / "v8.json").read_text()))
    idx = {u: i for i, u in enumerate(w)}
    N = len(stars)
    M = len(faces)
    A = lil_matrix((5 + len(w), N + M))
    for j, (d, s) in enumerate(stars):
        A[d, j] = 1
        for i in range(len(s)):
            A[5 + idx[link(d, s, i)], j] -= 1
    cost = np.zeros(N + M)
    for j, (t, v) in enumerate(faces.items()):
        for win in windows(t):
            A[5 + idx[win], N + j] += 1
        cost[N + j] = v / 1e10
    res = linprog(
        cost,
        A_eq=A.tocsr(),
        b_eq=np.r_[degree(2, 2, 1), np.zeros(len(w))],
        method="highs",
    )
    assert res.success
    prices = dict(
        zip(w, [round(float(x) * 1e10) for x in res.eqlin.marginals[5:]], strict=True)
    )
    over = max(sum(prices[q] for q in windows(t)) - v for t, v in faces.items())
    dual = [prices[q] - (over + 2) // 3 for q in w]
    (HERE / "v8.dual").write_text(json.dumps(dual, separators=(",", ":")) + "\n")


def project(data):
    stars, w, faces, V = setup(data)
    dual = json.loads((HERE / "v8.dual").read_text())
    assert all(type(u) is int for u in dual)
    prices = dict(zip(w, dual, strict=True))
    assert all(sum(prices[q] for q in windows(t)) <= v for t, v in faces.items())
    B = [
        V[t]
        + min(
            sum(prices[link(d, s, i)] for i in range(len(s)))
            for d, s in stars
            if t == d
        )
        for t in range(5)
    ]

    def margin(f, b, c):
        return (
            sum(i * j for i, j in zip(B, degree(f, b, c), strict=True))
            + data["base"][0]
            - 3104915430000
        )

    print("Link weights", len(w), "totals", B, flush=True)
    print(
        "Affine margin",
        margin(0, 0, 1),
        margin(1, 0, 1) - margin(0, 0, 1),
        margin(0, 1, 1) - margin(0, 0, 1),
        margin(0, 0, 2) - margin(0, 0, 1),
        flush=True,
    )
    assert margin(1, 0, 1) > margin(0, 0, 1) and margin(0, 1, 1) > margin(0, 0, 1)
    assert min(margin(0, 0, 2), margin(2, 3, 1), margin(4, 2, 1)) > 0
    assert margin(2, 4, 0) == -376192014
    return margin


if __name__ == "__main__":
    if "--generate" in sys.argv:
        generate()
    project(json.loads((HERE / "v8.json").read_text()))
