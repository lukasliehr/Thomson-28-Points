"""Direct proof for 78 chords through .90. This component assumes every hull edge is a contact."""

from pathlib import Path
import time, os, subprocess, sys

ROOT = Path(__file__).resolve().parent


def run(jobs):
    if not __debug__ or not 1 <= jobs <= 32:
        raise SystemExit("Keep assertions enabled and use 1 to 32 workers.")
    for key in (
        "OPENBLAS_NUM_THREADS",
        "MKL_NUM_THREADS",
        "OMP_NUM_THREADS",
        "RAYON_NUM_THREADS",
    ):
        os.environ[key] = "1"

    def check(file, *args):
        t = time.monotonic()
        print("Checking", file, *args, flush=True)
        subprocess.run(
            [sys.executable, "-B", "-u", file, *map(str, args)], cwd=ROOT, check=True
        )
        print("Verified", file, round(time.monotonic() - t, 3), "seconds", flush=True)

    start = time.monotonic()
    for f in (
        "caps/check",
        "caps/check_cap",
        "caps/exposure",
        "caps/height",
        "caps/pack",
        "caps/crossing",
        "incidence/three",
        "incidence/triangle",
        "incidence/sector",
        "incidence/star",
        "incidence/count",
        "separators/check",
    ):
        check(f + ".py")
    check("frontier/census.py", jobs)
    check("frontier/resolve.py", jobs)
    check("mixed/check40.py", min(jobs, 3))
    check("mixed/check221.py", min(jobs, 3))
    check("collar/verify.py")
    print(
        "PASS  Stationary competitors with 78 chords through .90 are congruent to X.",
        round(time.monotonic() - start, 2),
        "seconds",
    )


if __name__ == "__main__":
    run(int(sys.argv[1]) if len(sys.argv) > 1 else 3)
