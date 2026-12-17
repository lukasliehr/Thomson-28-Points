"""Use the stored, separately compared outputs of the wider pair calculation."""

from finish import HERE, verify, require, sys
from last import test

if __name__ == "__main__":
    jobs = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    for edge in (870, 900):
        data = (HERE.parent / "pending" / f"left{edge}.txt").read_text().splitlines()
        require(len(data) == {870: 27, 900: 373}[edge])
        left = verify(data, edge, jobs)
        require(len(left) == (8 if edge == 900 else 0))
        if edge == 900:
            test(left)
    print(
        "PASS  Mixed branches, at most one four. Through .87 empty, through .90 only 19, 22 and 205."
    )
    import subprocess

    subprocess.run([sys.executable, "-B", HERE / "peel.py"], check=True)
    subprocess.run([sys.executable, "-B", HERE / "shell.py"], check=True)
    subprocess.run([sys.executable, "-B", HERE / "rows.py"], check=True)
