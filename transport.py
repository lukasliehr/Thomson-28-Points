"""Express all open contact graphs in the labels of the exact candidate."""

from remaining import ROOT, records, rows, edges, combinations, defaultdict, sys
from itertools import product
from collections import Counter

sys.path.insert(0, str(ROOT / "local"))
from candidate import candidate, dot, PAIRS
from flint import fmpq as Q


def signature(edges, marks=()):
    """Canonical edge-coloured adjacency, with the realizing vertex order."""
    adj = [0] * 28
    long = [0] * 28
    for A, pairs in [(adj, edges), (long, marks)]:
        for i, j in pairs:
            A[i] |= 1 << j
            A[j] |= 1 << i

    def search(groups):
        while True:
            masks = [sum(1 << j for j in c) for c in groups]
            refine = []
            for C in groups:
                if len(C) == 1:
                    refine.append(C)
                    continue
                bins = defaultdict(list)
                for i in C:
                    sig = tuple(
                        (a[i] & m).bit_count() for a in (adj, long) for m in masks
                    )
                    bins[sig].append(i)
                refine.extend(bins[s] for s in sorted(bins))
            if len(groups) == len(refine):
                break
            groups = refine
        if len(groups) == 28:
            order = [c[0] for c in groups]
            assert sorted(order) == list(range(28))
            key = tuple(
                sum(((a[i] >> j) & 1) << pos for pos, j in enumerate(order))
                for a in (adj, long)
                for i in order
            )
            return key, order
        _, k = min((len(c), i) for i, c in enumerate(groups) if len(c) > 1)
        C = groups[k]
        return min(
            search(groups[:k] + [[v], [x for x in C if x != v]] + groups[k + 1 :])
            for v in C
        )

    return search([list(range(28))])


def transport(P, S):
    return {tuple(sorted((P[i], P[j]))) for i, j in S}


def data():
    x = candidate()
    T = {(i, j) for i, j in PAIRS if dot(x[i], x[j]) > Q(119, 200)}
    assert len(T) == 78
    # Of the six neighbours of each tetrahedral vertex, select the
    # edges with two degree-five opposite vertices.
    adj = [set() for _ in range(28)]
    for i, j in T:
        adj[i].add(j)
        adj[j].add(i)
    reverse = {}
    for i, j in sorted(T):
        a, b = sorted(adj[i] & adj[j])
        if len(adj[i]) == len(adj[j]) == 6 and len(adj[a]) == len(adj[b]) == 5:
            reverse[i, j] = (a, b)
    assert len(reverse) == 12
    assert {i for i, j in reverse} == set(range(4)) and {j for i, j in reverse} == set(
        range(4, 16)
    )
    # Each centre has three replacements on its own triple of degree-five vertices.
    small = []
    for i in range(4):
        pairs = {u for (a, b), u in reverse.items() if a == i}
        V = {a for p in pairs for a in p}
        assert len(V) == 3 and pairs == set(combinations(sorted(V), 2))
        small += sorted(V)
    assert sorted(small) == list(range(16, 28))
    return T, reverse


def compute(words, positions):
    T, R = data()
    targets = {}
    for L in (2, 3):
        for S in combinations(sorted(R), L):
            if len({a for a, b in S}) != L:
                continue
            key, order = signature(T - set(S))
            targets.setdefault(key, (S, order))
    output = "row template flips permutation_to_candidate\n"
    template = {}
    count = Counter()
    seen = set()
    for r, (i, L, v, *ids) in enumerate(positions):
        E = edges(words[i])
        M = {E[b] for b in ids}
        H = set(E) - M
        assert len(H) == 78 - L and len(M) == L
        key, order = signature(H)
        assert key in targets, (i, ids)
        S, dest = targets[key]
        P = [dest[order.index(j)] for j in range(28)]
        assert sorted(P) == list(range(28))
        assert transport(P, H) == T - set(S)
        actual = transport(P, M)
        switches = []
        corners = set()
        for e in S:
            f = R[e]
            assert (e in actual) ^ (f in actual)
            switches.append(int(f in actual))
            assert all(tuple(sorted((a, b))) in transport(P, H) for a in e for b in f)
            corners.update(e + f)
        assert len(corners) == 4 * L
        assert actual == {R[e] if s else e for e, s in zip(S, switches, strict=True)}
        degree = Counter(a for e in H for a in e)
        assert Counter(degree.values()) == Counter({5: 12 + 2 * L, 6: 16 - 2 * L})
        assert set(P[j] for j in range(28) if degree[j] == 5) == set(
            range(16, 28)
        ).union(a for e in S for a in e)
        number = template.setdefault(S, len(template))
        count[number] += 1
        seen.add(signature(H, M)[0])
        output += (
            f"{r} {number} {''.join(map(str, switches))} "
            + " ".join(map(str, P))
            + "\n"
        )
    table = "template rows missing_candidate_chords\n"
    for s, k in template.items():
        table += f"{k} {count[k]} " + " ".join(f"{a}-{b}" for a, b in s) + "\n"
    print(table, end="")
    print(
        "PASS  Positions",
        len(positions),
        "marked hull classes",
        len(seen),
        "contact graph classes",
        len(template),
    )
    return table, output


def main(write=False):
    words = [l.split()[0] for l in rows("residual/hulls.xz")]
    a, b = compute(words, records("remaining.txt"))
    for name, value in [("templates.txt", a), ("transport.txt", b)]:
        path = ROOT / name
        if write:
            path.write_text(value)
        assert path.read_text() == value


if __name__ == "__main__":
    main("--write" in sys.argv)
