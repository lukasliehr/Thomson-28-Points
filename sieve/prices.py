from pathlib import Path
import json, sys


def export(paths):
    print(len(paths))
    for file in paths:
        d = json.loads(Path(file).read_text())
        assert len(d["lam"]) == 3 and len(d["face"]) == 165
        print(d["base"][0] - 3104915430000, *d["vertex"], *d["face"])


if __name__ == "__main__":
    export(sys.argv[1:])
