"""Reproducible source archives. No dependency on build output or earlier projects."""

from pathlib import Path
import hashlib, io, tarfile, sys

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "output"
OUT.mkdir(exist_ok=True)


def core():
    groups = {
        "": "verify.py requirements.txt",
        "core": "README.md area.py five.py two.cpp five.npz",
        "logs": "core.txt",
        "local": "README.md candidate.py candidate.txt check.py equilibrium.npz positive.cpp scalar.py trial.py",
        "caps": "README.md EXPOSURE.md check.py certificate.json check_cap.py cap.json trial.txt exposure.py jets.json gap_check.py gap.json pack.py",
        "sieve": "README.md run.py edge.py labels.cpp scan.cpp family.cpp verify.py prices.py short850.json engine/* vendor/*",
        "maps": "README.md angles.cpp check.py check_exclusions.py fast.py h6.txt replay.py",
        "separators": "kernel.py",
        "wedge": "README.md check.py *.json",
    }
    files = {}
    for folder, s in groups.items():
        for g in s.split():
            paths = list((ROOT / folder).glob(g))
            if not paths:
                raise FileNotFoundError(g)
            for p in paths:
                if p.is_file():
                    files[str(p.relative_to(ROOT))] = p.read_bytes()
    files["README.md"] = (ROOT / "core/START.md").read_bytes()
    return files


def full():
    names = [
        "README.md",
        "ROUTE.md",
        "SOURCES.md",
        "requirements.txt",
        "requirements-search.txt",
        "verify.py",
        "package.py",
        ".gitignore",
    ]
    files = {p: (ROOT / p).read_bytes() for p in names}
    for folder in (
        "core",
        "caps",
        "extend",
        "incidence",
        "local",
        "logs",
        "sieve",
        "wedge",
        "separators",
        "maps",
        "pending",
    ):
        for p in (ROOT / folder).rglob("*"):
            name = p.relative_to(ROOT)
            if (
                p.is_file()
                and not {"tmp", "__pycache__", ".ruff_cache"}.intersection(name.parts)
                and p.suffix not in [".pyc", ".so"]
            ):
                files[str(name)] = p.read_bytes()
    return files


def archive(label, files):
    name = "Thomson28-" + label
    files["SHA256SUMS"] = "".join(
        hashlib.sha256(v).hexdigest() + "  " + p + "\n"
        for p, v in sorted(files.items())
    ).encode()
    file = OUT / (name + ".tar.xz")
    with tarfile.open(file, "w:xz", preset=7) as t:
        for path, v in sorted(files.items()):
            h = tarfile.TarInfo(name + "/" + path)
            h.size = len(v)
            h.mode = 0o755 if path.endswith(".sh") else 0o644
            t.addfile(h, io.BytesIO(v))
    print(
        name,
        len(files),
        "files",
        file.stat().st_size,
        "bytes",
        hashlib.sha256(file.read_bytes()).hexdigest(),
    )


if __name__ == "__main__":
    archive("core", core())
    if "--core" not in sys.argv:
        archive("research", full())
