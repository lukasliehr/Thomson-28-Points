"""Look for short flip paths to the candidate. A final permutation is checked directly."""

import sys
from pathlib import Path
from itertools import combinations
from finish import labels, N, I, J
from replay import PERMS, graphs
from edge import code


def graphset(c, p=range(N)):
    return {tuple(sorted((p[i], p[j]))) for i, j, t in zip(I, J, labels(c)) if t < 0}


base = graphset(code(graphs[221]), PERMS[221])


def adj(g):
    a = [set() for _ in range(N)]
    for i, j in g:
        a[i].add(j)
        a[j].add(i)
    return a


def colors(g):
    a = adj(g)
    return [(len(z), tuple(sorted(len(a[t]) for t in z))) for z in a]


def match(g, t):
    v = colors(g)
    w = colors(t)
    a = adj(g)
    b = adj(t)
    p = [-1] * N

    def dfs(left, unused):
        if not left:
            return p[:]
        j = max(left, key=lambda j: (len(a[j] - left), -v.count(v[j])))
        for i in unused:
            if w[i] != v[j] or any(p[k] not in b[i] for k in a[j] - left):
                continue
            p[j] = i
            out = dfs(left - {j}, unused - {i})
            if out is not None:
                return out
        return None

    return dfs(set(range(N)), set(range(N)))


def analyze():
    rows = (
        (Path(__file__).resolve().parents[1] / "pending/left900.txt")
        .read_text()
        .splitlines()
    )
    todo = {i: graphset(rows[i]) for i in [19, 22, 205]}
    sig = {i: sorted(colors(t)) for i, t in todo.items()}
    active = [(base, [])]
    print("base", len(base))
    for k in range(1, 4):
        nxt = []
        for g, history in active:
            a = adj(g)
            for e in sorted(g & base):
                if history and e <= history[-1][0]:
                    continue
                i, j = e
                if len(a[i] & a[j]) != 2:
                    continue
                z = tuple(sorted(a[i] & a[j]))
                if z in g or z in base:
                    continue
                t = g - {e} | {z}
                if k < 3:
                    nxt.append((t, history + [(e, z)]))
                m = sorted(colors(t))
                for u in list(todo):
                    if m != sig[u]:
                        continue
                    p = match(todo[u], t)
                    if p is None:
                        continue
                    assert graphset(rows[u], p) == t
                    print("matched", u, k, history + [(e, z)], p, flush=True)
                    del todo[u]
                if not todo:
                    return True
        active = nxt
        print("depth", k, "unmatched", list(todo), flush=True)


if __name__ == "__main__":
    if not analyze():
        raise ArithmeticError("missing flip path")
