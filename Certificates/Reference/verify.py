"""Run independent checks from a fresh working directory with assertions enabled."""

from pathlib import Path
import os, sys, time, subprocess, argparse, tempfile

ROOT = Path(__file__).resolve().parent


def concurrent(commands):
    """Run the compact proof once, overlapping independent file comparisons.

    The first three groups regenerate the common proposals, verify the disk
    enumeration and check the remaining independent inputs. The last three
    groups read the common proposals. Every producer must pass, even when
    a downstream test has already checked a file against its expected output.
    """
    from concurrent.futures import ThreadPoolExecutor
    from threading import Lock

    groups = [[] for _ in range(6)]
    for cmd in commands:
        file = cmd[0]
        if file == "matching/run.py":
            i = 0
        elif file.startswith("matching/"):
            i = 3
        elif file.startswith(("fan2/", "many/")) or file == "near/two.py":
            i = 4
        elif file.startswith("grouped/"):
            i = 5
        elif file.startswith(("residual/", "high/", "valence/", "fan/", "sieve/")):
            i = 1
        else:
            i = 2
        groups[i].append(cmd)
    assert len(commands) == 52 and len(groups[0]) == 1
    lock = Lock()

    def run(group):
        for file, *args in group:
            with lock:
                print("Checking", file, *args, flush=True)
            t = time.monotonic()
            result = subprocess.run(
                [sys.executable, "-B", "-u", file, *map(str, args)],
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
            )
            with lock:
                print(result.stdout.decode(), end="", flush=True)
                result.check_returncode()
                print(
                    "Verified",
                    file,
                    round(time.monotonic() - t, 3),
                    "seconds",
                    flush=True,
                )
        return len(group)

    with ThreadPoolExecutor(max_workers=3) as pool:
        first = [pool.submit(run, g) for g in groups[:3]]
        first[0].result()
        rest = [pool.submit(run, g) for g in groups[3:]]
        completed = sum(f.result() for f in first + rest)
        assert completed == len(commands)
        print("Verified all", completed, "compact proof steps.", flush=True)


def verify(stage, jobs, output=None, parallel=False):
    if not __debug__:
        raise SystemExit("Run without -O")
    os.chdir(ROOT)
    for k in (
        "OPENBLAS_NUM_THREADS",
        "MKL_NUM_THREADS",
        "OMP_NUM_THREADS",
        "RAYON_NUM_THREADS",
    ):
        os.environ[k] = "1"

    plan = []
    if parallel and (stage != "compact" or output is None):
        raise ValueError(
            "Parallel verification requires compact mode and a work directory."
        )

    def check(file, *args):
        if parallel:
            plan.append((file, *args))
            return
        t = time.monotonic()
        print("Checking", file, *args, flush=True)
        subprocess.run([sys.executable, "-B", "-u", file, *map(str, args)], check=True)
        print("Verified", file, round(time.monotonic() - t, 3), "seconds", flush=True)

    t0 = time.monotonic()
    if stage in ("current", "compact", "closure") and not 1 <= jobs <= 32:
        raise SystemExit("Use 1 through 32 workers.")
    if stage in ("current", "compact"):
        compact = stage == "compact"
        if compact:
            from triangle import GEOMETRY

            for file in GEOMETRY:
                check(file + ".py")
            check("mixed/check40.py", min(jobs, 3))
            check("mixed/check221.py", min(jobs, 3))
            check("collar/verify.py")
        else:
            check("triangle.py", jobs)
        for file in (
            "long/prove",
            "long/triangle",
            "long/lens",
            "profiles87/wide",
            "profiles87/one",
        ):
            check(file + ".py")
        check("sieve/run.py", "--broad", "--jobs", jobs)
        check("valence/run.py", jobs)
        check("mixed/one/longproof.py")
        check("mixed/one/finish.py", min(3, jobs))
        check("collar/verify.py", "--marked")
        if compact:
            check("residual/reprice.py", jobs, "--hulls-only")
        else:
            check("diagonal/run.py", jobs)
            check("residual/reprice.py", jobs)
            check("residual/roles.py")
        check("high/run.py", jobs)
        check("high/tighten.py")
        check("fan/run.py", jobs)
        if not compact:
            check("single/run.py", jobs)
        with tempfile.TemporaryDirectory() as d:
            folder = output.resolve() if output is not None else Path(d)
            check(
                "matching/run.py",
                jobs,
                "--out",
                folder,
                *(["--low"] if compact else []),
            )
            if compact:
                check("shallow/check_low.py", jobs)
            check("matching/twocuts.py", folder, jobs)
            check("matching/twocheck.py", folder, jobs)
            check("matching/paired.py", folder, jobs)
            check("matching/twocheck.py", folder, jobs, "--paired")
            check("matching/groups.py", folder, jobs)
            check("matching/groupcheck.py", folder, jobs)
            check("matching/isolate.py", folder, jobs)
            check("matching/isolated_check.py", folder, jobs)
            check("matching/polish.py", folder, jobs)
            check("matching/polished_check.py", folder, jobs)
            check("matching/regular.py", folder, jobs)
            check("fan2/all.py", folder, jobs)
            check("many/run.py", folder, jobs)
            check("near/two.py", folder, jobs)
            check("near/one.py", jobs)
            check("narrow/base.py", jobs)
            check("narrow/last.py", jobs)
            check("grouped/counts.py", folder, jobs)
            check("grouped/terminal.py", folder, jobs)
        if compact:
            check("shallow/endgame.py", jobs)
        else:
            check("finish/check_leaves.py", jobs)
            check("remaining.py")
            check("transport.py")
            check("finish/boxes.py")
    if stage in ("current", "compact", "closure"):
        check("closure/check.py", jobs)
    if stage in ("all", "core", "geometry"):
        for file in ("check", "check_cap", "exposure", "pack"):
            check("caps/" + file + ".py")
        check("core/area.py")
        check("wedge/check.py")
    if stage in ("all", "core", "local"):
        check("local/check.py", *(["--stationary"] if stage == "core" else []))
    if stage in ("all", "core", "sieve"):
        check("sieve/run.py", "--jobs", jobs)
    if stage in ("all", "geometry"):
        for file in (
            "caps/height",
            "caps/crossing",
            "incidence/three",
            "incidence/triangle",
            "incidence/sector",
            "incidence/star",
            "incidence/count",
            "separators/check",
        ):
            check(file + ".py")
    if stage in ("all", "maps"):
        check("local/modes.py")
        check("maps/replay.py", min(4, jobs))
    if stage in ("all", "survey"):
        check(
            "sieve/run.py",
            "--survey",
            "--jobs",
            jobs,
            *(["--out", output] if output else []),
        )
    if stage in ("all", "angular"):
        check("sieve/join.py", jobs)
        check("sieve/labelling.py")
    if stage in ("all", "extension"):
        check("extend/run.py", jobs)
    if parallel:
        concurrent(plan)
    print(
        "PASS",
        stage,
        round(time.monotonic() - t0, 2),
        "seconds.",
        "Global minimum and uniqueness up to congruence checked."
        if stage in ("current", "compact")
        else "Only the selected component was run.",
        flush=True,
    )


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument(
        "stage",
        nargs="?",
        default="compact"
        if (ROOT / "COMPACT.md").exists()
        else "current"
        if (ROOT / "closure/check.py").exists()
        else "core",
        choices=[
            "current",
            "compact",
            "closure",
            "core",
            "geometry",
            "local",
            "sieve",
            "maps",
            "survey",
            "angular",
            "extension",
            "all",
        ],
    )
    ap.add_argument("--jobs", type=int, default=3)
    ap.add_argument("--out", type=Path)
    ap.add_argument(
        "--parallel",
        action="store_true",
        help="Compact mode only. Run up to three programs concurrently, each with at most --jobs workers.",
    )
    args = ap.parse_args()
    if args.parallel and args.stage != "compact":
        ap.error("--parallel requires compact mode")
    if args.out is not None:
        # Keep the caller's path when the verifier changes into Reference.
        args.out = args.out.resolve()
        if args.out.exists() and (not args.out.is_dir() or any(args.out.iterdir())):
            ap.error("--out must be a new or empty directory")
    if args.parallel and args.out is None:
        with tempfile.TemporaryDirectory() as work:
            verify(args.stage, args.jobs, Path(work), parallel=True)
    else:
        verify(args.stage, args.jobs, args.out, args.parallel)
