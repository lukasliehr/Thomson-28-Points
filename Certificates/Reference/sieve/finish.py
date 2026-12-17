"""Small harmonic witnesses on representatives, with a checked full adjacency match."""

import sys, tempfile
from pathlib import Path
from collections import Counter
import numpy as np
from multiprocessing import get_context
from angles import labels, I, J, N, A, S, U, certify, setup, require

HERE = Path(__file__).resolve().parent


def canonical(row):
    # A matching word is sufficient. There is no need to test canonical minimality.
    c = labels(row)
    neigh = [set() for _ in range(N)]
    for i, j, z in zip(I, J, c):
        if z < 0:
            neigh[int(i)].add(int(j))
            neigh[int(j)].add(int(i))
    require(all(len(s & neigh[j]) == 2 for s in neigh for j in s))
    least = 100
    keys = []
    for i in range(N):
        if len(neigh[i]) < least:
            least = len(neigh[i])
            keys = []
        if len(neigh[i]) == least:
            for j in sorted(neigh[i]):
                for k in sorted(neigh[i] & neigh[j]):
                    keys.append((i, j, k))

    def relabel(i, j, k):
        seen = [-1] * N
        seq = []

        def add(a, b, c):
            if seen[a] < 0:
                seen[a] = len(seq)
                seq.append((a, b, c))

        add(i, j, k)
        add(j, k, i)
        add(k, i, j)
        for a, b, c in seq:
            used = set()
            for u in range(len(neigh[a])):
                require(b not in used and b in neigh[a] and c in neigh[b])
                used.add(b)
                add(c, a, b)
                q = neigh[a] & neigh[c] - {b}
                require(len(q) == 1)
                b, c = c, q.pop()
        require(len(seq) == N)
        return b"".join(
            bytes([len(neigh[a])] + sorted(seen[t] for t in neigh[a]))
            for a, _, _ in seq
        )

    return min(relabel(i, j, k) for i, j, k in keys)


def representatives(rows):
    by = {}
    for i, row in enumerate(rows):
        by.setdefault(canonical(row), []).append(i)
    print(
        "induced adjacency classes", len(by), "from", len(rows), "records", flush=True
    )
    return list(by.values())


def pack(work, edge, dest=None):
    rows = (work / "left15-16-108").read_text().splitlines()
    data = {}
    groups = representatives(rows)
    for indices in groups:
        j = indices[0]
        if not (work / f"t{j}.npz").exists():
            continue
        src = np.load(
            work / f"new{j}.npz"
            if (work / f"new{j}.npz").exists()
            else work / f"t{j}.npz"
        )
        data["c" + str(j)] = rows[j]
        for name, scale, dtype in [
            ("F", S, np.int32),
            ("h", A, np.int64),
            ("B", A, np.int64),
        ]:
            data[name + str(j)] = np.rint(src[name] * scale).astype(dtype)
    np.savez_compressed(dest or HERE / f"e{edge}.npz", **data)


def test(i):
    row, f, h, b = todo[i]
    v = certify(
        lib, i, f, h, b, {}, 45 * U * U // 10**6, 90, width=edge, labels=labels(row)
    )
    if v <= 0:
        v = certify(
            lib, i, f, h, b, {}, 3 * U * U // 10**6, 150, width=edge, labels=labels(row)
        )
    return v > 0


def verify(rows, width, jobs, source=None):
    global todo, edge, lib
    edge = width
    todo = {}
    targets = {}
    for j in representatives(rows):
        targets[canonical(rows[j[0]])] = j
    with np.load(source or HERE / f"e{edge}.npz", allow_pickle=False) as data:
        for field in data.files:
            if field.startswith("c"):
                idx = field[1:]
                row = str(data[field].item())
                c = canonical(row)
                if c in targets:
                    todo[int(idx)] = (row, *(data[k + idx] for k in "FhB"))
    done = set()
    with tempfile.TemporaryDirectory() as work:
        lib = setup(work)
        with get_context("fork").Pool(jobs) as p:
            outs = p.map(test, todo.keys(), chunksize=1)
        for i, ok in zip(todo, outs, strict=True):
            if ok:
                done.add(canonical(todo[i][0]))
            else:
                print("unresolved price", i, flush=True)
    left = [rows[ls[0]] for k, ls in targets.items() if k not in done]
    print(
        "angular maximum",
        edge,
        "discharged classes",
        len(done),
        "remaining classes",
        len(left),
        flush=True,
    )
    return left


if __name__ == "__main__":
    folder = Path(sys.argv[1])
    width = int(sys.argv[2])
    if len(sys.argv) > 3 and sys.argv[3] == "pack":
        pack(folder, width)
    else:
        left = verify((folder / "left15-16-108").read_text().splitlines(), width, 3)
        (folder / "angular_left").write_text("".join(r + "\n" for r in left))
