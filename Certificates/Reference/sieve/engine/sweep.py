"""Generate trial factors for a list of graph codes. Only integers in replay.cpp decide exclusions."""

from pathlib import Path
from subprocess import run
import time, resource, shutil, tempfile

BASE = Path(__file__).resolve().parents[1]


def cpu():
    r = resource.getrusage(resource.RUSAGE_CHILDREN)
    return r.ru_utime + r.ru_stime


def sweep(
    exedir,
    mode,
    file,
    d=8,
    r=8,
    m=16,
    steps=168,
    scale=0.12,
    sd=0.018,
    tol=0.008,
    threads=4,
    output=None,
    key="",
    save=None,
    bounds=None,
):
    k = f"{d}-{r}-{m}"
    solver = exedir / ("solve" + k)
    check = exedir / ("verify" + k)
    table = exedir / ("table" + k)
    assert all(p.exists() for p in (solver, check, table)), (solver, check, table)
    istart = time.perf_counter()
    cpu0 = cpu()
    count = hits = 0
    search = verify = 0.0
    if output is not None:
        output = Path(output).open("wb")

    def process(rows, path):
        nonlocal count, hits, search, verify
        if not rows:
            return
        g = path / "list"
        a = path / "classes"
        f = path / "factor"
        q = path / "receipt"
        g.write_bytes(b"".join(rows))
        run([check, str(mode), "1", g, "labels", "-", "-", a], check=True)
        t = time.perf_counter()
        run(
            [
                solver,
                str(steps),
                str(scale),
                str(sd),
                str(tol),
                str(len(rows)),
                str(threads),
                a,
                f,
                *map(str, map(float, bounds)),
            ],
            stderr=-1,
            check=True,
        )
        search += time.perf_counter() - t
        t = time.perf_counter()
        run([check, str(mode), str(threads), g, "verify", table, f, q], check=True)
        verify += time.perf_counter() - t
        ok = q.read_bytes()
        assert len(ok) == len(rows) and max(ok) <= 1
        if output is not None:
            output.writelines(
                row for row, test in zip(rows, ok, strict=True) if not test
            )
        if save:
            dest = Path(save)
            dest.mkdir(exist_ok=True)
            for a1 in (g, f, q):
                shutil.copyfile(a1, dest / (a1.name + str(count)))
        count += len(rows)
        hits += sum(ok)
        print(
            key,
            "n",
            count,
            "excluded",
            hits,
            "left",
            count - hits,
            "time",
            round(time.perf_counter() - istart, 3),
            "fit",
            round(search, 3),
            "check",
            round(verify, 3),
            "cpu",
            round(cpu() - cpu0, 3),
            flush=True,
        )

    with tempfile.TemporaryDirectory(dir=exedir) as td:
        rows = []
        for line in Path(file).open("rb"):
            rows.append(line)
            if len(rows) >= 8192:
                process(rows, Path(td))
                rows = []
        process(rows, Path(td))
    if output is not None:
        output.close()
    return count, hits
