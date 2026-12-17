"""Restate every unresolved leaf in the same twelve candidate edge columns."""

import sys
from pathlib import Path
from collections import Counter, defaultdict

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
from transport import data, transport
from candidate import SIGNS
from remaining import records, edges, rows, combinations


def action(T, order):
    result = set()
    for u in range(3):
        for sign in SIGNS:
            P = []
            for b in range(7):
                start = 1 if b <= 3 else 4
                block = 0 if b == 0 else start + (b - start + u) % 3
                for s in SIGNS:
                    q = tuple(sign[a] * s[a - u] for a in range(3))
                    P.append(4 * block + SIGNS.index(q))
            assert sorted(P) == list(range(28)) and transport(P, T) == T
            result.add(
                tuple(order.index(tuple(sorted((P[i], P[j])))) for i, j in order)
            )
    assert len(result) == 12 and tuple(range(12)) in result
    assert all(tuple(x[j] for j in y) in result for x in result for y in result)
    return result


def main(write=False):
    T, R = data()
    order = sorted(R)
    text = "row bound " + " ".join(f"{a}-{b}" for a, b in order) + "\n"
    words = [s.split()[0] for s in rows("residual/hulls.xz")]
    allpairs = list(combinations(range(28), 2))
    lookup = {}
    cases = records("remaining.txt")
    images = (ROOT / "transport.txt").read_text().splitlines()[1:]
    for n, ((i, L, b, *ids), line) in enumerate(zip(cases, images, strict=True)):
        r, t, bits, *labels = line.split()
        assert int(r) == n and bits == "0" * L
        P = list(map(int, labels))
        M = {edges(words[i])[j] for j in ids}
        target = transport(P, M)
        assert target <= R.keys() and len(target) == L
        lookup[i, tuple(ids)] = n, P, target, b
    groups = defaultdict(list)
    for i, L, v, *rest in records("finish/open.txt"):
        key = i, tuple(rest[:L])
        if key not in lookup:
            continue
        n, P, S, b = lookup[key]
        assert v <= 0
        status = {e: "M" for e in S}
        for token in rest[L:]:
            assert 1 <= abs(token) <= 378
            (edge,) = transport(P, [allpairs[abs(token) - 1]])
            assert edge in R and edge not in status
            status[edge] = "1" if token > 0 else "0"
        assert status.keys() == R.keys()
        word = "".join(status[e] for e in order)
        groups[n].append((word, max(b, v)))
    assert sorted(groups) == list(range(len(cases)))
    permutations = action(T, order)
    total = 0
    for n, items in sorted(groups.items()):
        assert len({key for key, v in items}) == len(items)
        L = cases[n][1]
        assert 2 <= L <= 3
        marks = {i for i, c in enumerate(items[0][0]) if c == "M"}
        assert len(marks) == L
        stabilizer = [p for p in permutations if {p[i] for i in marks} == marks]
        score = dict(items)
        reps = {}
        kept = 0
        for word, v in items:
            assert {i for i, c in enumerate(word) if c == "M"} == marks
            orbit = {"".join(word[j] for j in p) for p in stabilizer}
            if not orbit <= score.keys():
                continue
            kept += 1
            reps[min(orbit)] = max(score[q] for q in orbit)
        for word, v in sorted(reps.items()):
            assert 3 <= word.count("1") + L <= 8
            marked = [
                word[a : a + 3] for a in range(0, 12, 3) if "M" in word[a : a + 3]
            ]
            assert len(marked) == L and all(w.count("1") <= 1 for w in marked)
            if L == 3:
                assert sum(w.count("1") for w in marked) <= 1
            text += f"{n} {v} " + " ".join(word) + "\n"
        total += len(reps)
        print(
            "Row",
            n,
            "initial assignments",
            len(items),
            "of",
            2 ** (12 - L),
            "stabilizer",
            len(stabilizer),
            "kept",
            kept,
            "representatives",
            len(reps),
            "minimum billionths",
            min(reps.values()),
            "by number high",
            sorted(Counter(s.count("1") for s in reps).items()),
        )
    assert total == 165
    path = HERE / "boxes.txt"
    if write:
        path.write_text(text)
    assert path.read_text() == text
    print("PASS  All retained assignments covered. Representatives", total)


if __name__ == "__main__":
    main("--write" in sys.argv)
