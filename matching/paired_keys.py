"""Group the two marked hull edges by full relabelled adjacency."""

from functools import lru_cache
from itertools import combinations


def classes(word, original):
    g = [{ord(x) - 97 for x in s} for s in word.split(",")]
    E = sorted((u, v) for u, row in enumerate(g) for v in row if u < v)
    assert len(E) == 78 and len(g) == 28

    @lru_cache(None)
    def orders(m):
        u, v = E[m]
        seq = []
        for a, b in [(u, v), (v, u)]:
            for c in sorted(g[a] & g[b]):
                S = [a, b, c]
                T = [(a, b, c)]
                for x, y, z in T:
                    for p, q, r in [(x, y, z), (y, z, x), (z, x, y)]:
                        (j,) = (g[p] & g[q]) - {r}
                        if j not in S:
                            S.append(j)
                            T.append((p, q, j))
                left = sorted(set(range(28)) - set(S))
                S.extend(left)
                assert sorted(S) == list(range(28)) and set(S[:2]) == {u, v}
                P = [S.index(x) for x in range(28)]
                key = tuple(sum(1 << P[w] for w in g[i]) for i in S)
                seq.append((key, P))
        assert len(seq) == 4
        return seq

    def mark(a, b):
        return min(
            (k, tuple(sorted((p[E[v][0]], p[E[v][1]]))))
            for u, v in [(a, b), (b, a)]
            for k, p in orders(u)
        )

    group = {}
    for b, a in combinations(range(78), 2):
        group.setdefault(mark(a, b), []).append((a, b))
    # A checked exclusion of any representative applies to every labelling.
    live = set(original)
    assert all(0 <= b < a < 78 for a, b in live)
    return [row for row in group.values() if all(edge in live for edge in row)]
