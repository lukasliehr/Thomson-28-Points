"""High degree profiles. First verify the full-domain geometric prerequisites."""

from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "profiles87"))
from one import verify, S


def run(key):
    f, b = map(int, key)
    eps = {"35": (8, 102), "54": (25, 200)}[key]
    price = verify(HERE / f"d{key}.json", eps=eps)
    m = min(price(f, b, l) for l in range(10))
    print(
        "Minimum at",
        f,
        b,
        "over all L (no pentagon)",
        m,
        "in units of 1/",
        S,
        flush=True,
    )
    assert m > 0
    print("PASS  Excluded", f, b, "without any graph enumeration.", flush=True)


if __name__ == "__main__":
    for key in sys.argv[1:] or ["35", "54"]:
        run(key)
