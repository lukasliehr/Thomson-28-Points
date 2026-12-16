"""Parents with zero or one four, plus the two-ring disk enumeration."""

from narrow import *
from run import build, prices, scan
import tempfile


def census(work, jobs):
    build(work)
    table = prices(work, "s90", ["short900.json"])
    rows = scan(work, table, jobs)
    assert len(rows) == 2933
    target = work / "disks"
    subprocess.run(
        [sys.executable, "-B", "-u", ROOT / "disk/run.py", str(jobs), "--emit", target],
        check=True,
    )
    rows += target.read_text().splitlines()
    assert len(rows) == 4794
    left = go(work / "fit", rows, jobs)
    if left != (HERE / "last.txt").read_text().splitlines():
        raise ArithmeticError(
            "Different list of survivors. Recheck the remaining records."
        )
    print("PASS  All .90 triangulations covered by the 309 recorded cells.", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    with tempfile.TemporaryDirectory() as d:
        census(Path(d), int(sys.argv[1]) if len(sys.argv) > 1 else 3)
