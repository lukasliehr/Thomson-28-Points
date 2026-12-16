"""One marked edge in a hull with at least two fours. Only integer checks remove a placement."""

from pathlib import Path
from collections import Counter
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "frontier"))
from narrow import np, Q, interval_table, tab, sweep, code, makesolver


def decode(line):
    w, x, y, z = line.split()
    m = int(x) + (int(y) << 32) + (int(z) << 64)
    assert (
        0 < int(x) + int(y) + int(z)
        and 0 <= int(x) < 2**32
        and 0 <= int(y) < 2**32
        and 0 <= int(z) < 2**14
    )
    c = code("28 " + w)
    e = sorted(
        chr(i + 97) + v
        for i, t in enumerate(w.split(","))
        for v in t
        if i + 97 < ord(v)
    )
    assert len(e) == 78
    return [c + u for i, u in enumerate(e) if m & (1 << i)]


def check(work, lines, jobs):
    work.mkdir(parents=True, exist_ok=True)
    rows = [row for ln in lines for row in decode(ln) if row.count("E") >= 2]

    def save(fn):
        print(
            "Placements",
            len(rows),
            sorted(Counter((s.count("E"), s.count("H")) for s in rows).items()),
            flush=True,
        )
        fn.write_text("".join(s + "\n" for s in rows))

    active = work / "words"
    save(active)
    b, c, h, a, mx = [1 - Q(v, 1000) ** 2 / 2 for v in (562, 903, 1160, 900, 1078)]
    for d, r, m, n in [(8, 8, 16, 180), (11, 12, 48, 660), (15, 16, 108, 1400)]:
        if not rows:
            break
        k = f"{d}-{r}-{m}"
        makesolver(work, d, r, m, diagonal=True)
        tables = [interval_table(-1, h, m, d)]
        for t in (1, 2, 3):
            hi = 1 - Q(97, 100) ** 2 / 2 if t == 1 else c
            tables.append(
                interval_table(2 * t * a * a / (1 + (t - 1) * b) - 1, hi, m, d)
            )
        tables.extend([interval_table(a, b, m, d), interval_table(mx, a, m, d)])
        out = np.stack(tables)
        assert (
            out.shape == (6, d + 1, m * (2 * d + 2))
            and out.dtype == np.int64
            and np.max(np.abs(out)) <= 2 * tab
        )
        out.tofile(work / ("table" + k))
        path = work / ("left" + k)
        sweep(
            work,
            0,
            active,
            d,
            r,
            m,
            n,
            tol=0.002,
            threads=jobs,
            output=path,
            key=k,
            bounds=(b, c, h, a),
        )
        active = path
        rows = path.read_text().splitlines()
        save(path)
    return rows


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check(
        Path(sys.argv[1]), Path(sys.argv[2]).read_text().splitlines(), int(sys.argv[3])
    )
