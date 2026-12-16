"""Retain only the five angular witnesses used after the short-edge sieve."""

from pathlib import Path
import numpy as np

p = Path(__file__).resolve().parent
book = np.load(p.parent / "maps/factors.npz", allow_pickle=False)
names = [s + t for s in "fhb" for t in ("z37", "z152", "z264", "short40", "850")]
np.savez_compressed(p / "five.npz", **{k: book[k] for k in names})
