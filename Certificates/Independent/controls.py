"""Negative controls. Change files only in a temporary copy of Reference."""

from pathlib import Path
import argparse, os, re, shutil, subprocess, sys, tempfile
import numpy as np

SOURCE = Path(__file__).resolve().parents[1] / "Reference"
if not __debug__:
    raise SystemExit("Run controls with assertions enabled.")


def controls(root, jobs):
    def reject(what, pattern, *cmd):
        p = subprocess.run(
            [sys.executable, "-B", *map(str, cmd)],
            cwd=root,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )
        if p.returncode == 0 or not re.search(pattern, p.stdout):
            raise RuntimeError(f"Unexpected result for {what}\n{p.stdout[-1200:]}")
        print("PASS  Rejected", what, flush=True)
        return p.stdout

    reject("disabled assertions", "Run without -O", "-O", "verify.py", "compact")
    points = root / "local/candidate.txt"
    rows = points.read_text().splitlines()
    rows[0] = "0 " + " ".join(rows[0].split()[1:])
    points.write_text("\n".join(rows) + "\n")
    reject(
        "an incorrect first coordinate",
        r"ArithmeticError: table\b",
        "local/candidate.py",
    )
    shutil.copyfile(SOURCE / "local/candidate.txt", points)

    scores = root / "near/scores.txt"
    scores.write_text("\n".join(scores.read_text().splitlines()[:-1]) + "\n")
    reject(
        "an omitted two-deletion record",
        r"len\(previous\) == len\(two\) == 311",
        "remaining.py",
        "--joint",
    )
    shutil.copyfile(SOURCE / "near/scores.txt", scores)

    boxes = root / "finish/boxes.txt"
    rows = boxes.read_text().splitlines()
    assert rows[1] != rows[2] and all(s.startswith("0 ") for s in rows[1:3])
    rows[1] = rows[2]
    boxes.write_text("\n".join(rows) + "\n")
    reject(
        "a duplicate word replacing a required word at unchanged row count",
        r"assert s == universe\(key\)",
        "shallow/endgame.py",
        jobs,
    )
    shutil.copyfile(SOURCE / "finish/boxes.txt", boxes)

    p = root / "closure/spline.npz"
    with np.load(p, allow_pickle=False) as f:
        arrays = {name: f[name] for name in f.files}
    for v in arrays.values():
        v[0] = 0
    np.savez(p, **arrays)
    log = reject(
        "zero coefficients on the first spline assignment",
        r"AssertionError: \(0, 0, -[0-9]+\)",
        "verify.py",
        "closure",
        "--jobs",
        jobs,
    )
    print(
        "Computed score in billionths",
        re.search(r"AssertionError: \(0, 0, (-[0-9]+)\)", log).group(1),
    )


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, choices=range(1, 33), default=3)
    args = ap.parse_args()
    for name in [
        "OPENBLAS_NUM_THREADS",
        "MKL_NUM_THREADS",
        "OMP_NUM_THREADS",
        "RAYON_NUM_THREADS",
    ]:
        os.environ[name] = "1"
    with tempfile.TemporaryDirectory() as d:
        dest = Path(d) / "Reference"
        shutil.copytree(
            SOURCE,
            dest,
            ignore=shutil.ignore_patterns(
                "tmp", "output", "__pycache__", ".venv", ".git"
            ),
        )
        controls(dest, args.jobs)
