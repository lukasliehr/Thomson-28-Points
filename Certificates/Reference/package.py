"""Reproducible source archives. No dependency on build output or earlier projects."""

from pathlib import Path
import hashlib, io, tarfile, sys

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "output"
OUT.mkdir(exist_ok=True)


def core():
    groups = {
        "": "verify.py requirements.txt",
        "parents": "README.md count.cpp replay.txt",
        "core": "README.md area.py five.py two.cpp five.npz",
        "logs": "core.txt",
        "local": "README.md candidate.py candidate.txt check.py equilibrium.npz positive.cpp scalar.py trial.py",
        "caps": "README.md EXPOSURE.md check.py certificate.json check_cap.py cap.json trial.txt exposure.py jets.json gap_check.py gap.json pack.py",
        "sieve": "README.md run.py edge.py labels.cpp scan.cpp family.cpp verify.py prices.py short850.json engine/* vendor/*",
        "maps": "README.md angles.cpp check.py check_exclusions.py fast.py h6.txt replay.py",
        "separators": "kernel.py PERIMETER.md",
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
    # The core introduction lives one directory deeper in the checkout.
    note = (ROOT / "core/START.md").read_text()
    for filename in ("README.md", "five.npz", "five.py"):
        note = note.replace(f"]({filename})", f"](core/{filename})")
    files["README.md"] = note.replace("](../", "](").encode()
    return files


def full():
    """Bundle exactly the research tree checked by the root inventory."""
    files = {}
    manifest = (ROOT / "SHA256SUMS").read_text()
    for entry in manifest.splitlines():
        digest, name = entry.split("  ", 1)
        if name in files or Path(name).is_absolute() or ".." in Path(name).parts:
            raise ValueError(name)
        data = (ROOT / name).read_bytes()
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(f"Hash mismatch for {name}")
        files[name] = data
    return files


def compact():
    """Omit the large binary witnesses superseded by the joint low-count proof."""
    files = full()
    keep = set(
        """
        closure/spline.npz collar/marked.npz collar/trial.npz
        finish/leaves.npz many/mixed.npz many/regular.npz
        matching/special.npz matching/turns.npz
        mixed/forty.npz mixed/one/long.npz mixed/one/rest.npz mixed/regular.npz
        narrow/last.npz narrow/seed.npy near/one.npz shallow/bounds.npz
    """.split()
    )
    if "shallow/reduced.npz" in files:
        keep.remove("finish/leaves.npz")
        keep.add("shallow/reduced.npz")
    if not keep <= files.keys():
        raise ValueError(sorted(keep - files.keys()))
    if "finish/leaves.npz" in keep:
        import numpy as np
        import zipfile

        ids = list(map(int, files["shallow/leaf-ids.txt"].split()))
        archive = io.BytesIO()
        with (
            np.load(io.BytesIO(files["finish/leaves.npz"]), allow_pickle=False) as data,
            zipfile.ZipFile(archive, "w") as out,
        ):
            for field in ("keys", "F", "h", "B", "turns"):
                raw = io.BytesIO()
                np.save(raw, data[field][ids], allow_pickle=False)
                info = zipfile.ZipInfo(field + ".npy")
                out.writestr(info, raw.getvalue(), compress_type=zipfile.ZIP_LZMA)
        files["shallow/reduced.npz"] = archive.getvalue()
        keep.remove("finish/leaves.npz")
        keep.add("shallow/reduced.npz")
    files = {
        p: v for p, v in files.items() if not p.endswith((".npz", ".npy")) or p in keep
    }
    note = (
        "This is the compact global proof package. Run "
        "`python -B verify.py compact --jobs 12`. "
        "The [joint low-count proof](shallow/README.md) replaces two searches. "
        "Data for historical modes and optional calculations are omitted.\n"
    )
    files["COMPACT.md"] = note.encode()
    if not (ROOT / "COMPACT.md").exists():
        files["README.md"] = (
            note
            + "\n"
            + files["README.md"]
            .decode()
            .replace("verify.py current", "verify.py compact")
        ).encode()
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
    if "--core" in sys.argv:
        archive("core", core())
    elif "--compact" in sys.argv or (ROOT / "COMPACT.md").exists():
        archive("compact", compact())
    else:
        archive("current", full())
