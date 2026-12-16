"""Express all open contact graphs in the labels of the exact candidate."""

from remaining import ROOT, records, rows, edges, combinations, defaultdict, sys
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
    assert {e for e in T if dot(x[e[0]], x[e[1]]) < Q(17, 25)} == set(reverse)
    assert all(dot(x[i], x[j]) > Q(3, 5) for i, j in T)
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
    # Each of these 12 edges covers two separate triangles of the hull.
    stars = {tuple(sorted(e + (i,))) for e, f in reverse.items() for i in f}
    assert len(stars) == 24 and len(set(reverse.values())) == 12
    assert all(set(combinations(t, 2)) <= T for t in stars)
    assert all(sum(a in t for t in stars) == 6 for a in range(4))
    return T, reverse


def compute(words, positions):
    T, R = data()
    # A single common 74-edge subgraph of the candidate triangulation.
    allowed = {(0, 7), (1, 15), (2, 11), (3, 4)}
    cases = [((0, 7), (1, 15)), ((0, 7), (3, 4)), ((0, 7), (1, 15), (2, 11))]
    covers = [allowed - {(2, 11)}, allowed - {(3, 4)}]
    assert set.union(*covers) == allowed
    # A nonsimplicial facet would admit another triangulation by one flip.
    ref = signature(T)[0]
    for e, f in R.items():
        assert f not in T and signature((T - {e}) | {f})[0] != ref
    print("All twelve single flips differ from the reference triangulation.")
    for domain in covers:
        assert domain <= set(R) and len(T - domain) == 75
        assert len({v for e in domain for v in e + R[e]}) == 12
    assert len(T - allowed) == 74 and len({v for e in allowed for v in e + R[e]}) == 16
    # Cauchy bound for the other diagonal of a contact quadrilateral.
    assert (4 - Q(85, 100) ** 2 - Q(9, 10) ** 2) ** 2 > (4 - Q(9, 10) ** 2) * (
        4 - Q(1447, 1000) ** 2
    )
    targets = {}
    for S in cases:
        key, order = signature(T - set(S), set(S))
        assert key not in targets
        targets[key] = (S, order)
    assert len({signature(T - set(S))[0] for S in cases}) == len(cases)
    output = "row template flips permutation_to_candidate\n"
    template = {}
    count = Counter()
    seen = set()
    for r, (i, L, v, *ids) in enumerate(positions):
        E = edges(words[i])
        M = {E[b] for b in ids}
        H = set(E) - M
        assert len(H) == 78 - L and len(M) == L
        key, order = signature(H, M)
        assert key in targets, (i, ids)
        S, dest = targets[key]
        assert set(S) <= allowed
        P = [dest[order.index(j)] for j in range(28)]
        assert sorted(P) == list(range(28))
        assert transport(P, H) == T - set(S)
        assert any(T - domain <= transport(P, H) for domain in covers)
        assert (0, 7) in S
        if set(S) == {(0, 7), (3, 4)}:
            # One positive cyclic shift of candidate coordinates takes
            # this pair to the four-exception comparison domain.
            pi = []
            for a in range(28):
                b, j = divmod(a, 4)
                start = 1 if b <= 3 else 4
                block = 0 if b == 0 else start + (b - start + 1) % 3
                pi.append(4 * block + [0, 2, 3, 1][j])
            assert sorted(pi) == list(range(28)) and transport(pi, T) == T
            assert transport(pi, S) == {(0, 9), (1, 8)}
        actual = transport(P, M)
        assert i == 1235 and actual == set(S) and transport(P, E) == T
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
    assert len(positions) == len(seen) == len(template) == 3
    print(table, end="")
    print(
        "Every row has the full candidate triangulation. No diagonal switches are needed."
    )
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
