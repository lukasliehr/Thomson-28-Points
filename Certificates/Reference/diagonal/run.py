"""One quadrilateral after the global survey, link bounds and marked local check."""

import sys, tempfile, subprocess
from pathlib import Path
from initial import HERE, collect


def run(jobs):
    if not __debug__ or not 1 <= jobs <= 32:
        raise SystemExit("Use 1 through 32 workers with assertions enabled.")
    with tempfile.TemporaryDirectory() as d:
        path = Path(d)
        rows = collect(path, jobs)
        assert len(rows) == 6849
        print("Two rings", len(rows), flush=True)
        (path / "many").write_text("".join(v + "\n" for v in rows))
        subprocess.run([sys.executable, "-B", HERE / "filter.py", path], check=True)


if __name__ == "__main__":
    run(int(sys.argv[1]) if len(sys.argv) > 1 else 3)
