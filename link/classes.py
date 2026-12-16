"""The triple of opposite degrees on each face determines three link windows."""

from collections import Counter
import itertools as it
import json
from pathlib import Path

C = range(4)
ALL = tuple(it.combinations_with_replacement(range(16), 3))


def split(s):
    return s // 4, s % 4


def window(d, a, b):
    return (d, min(a, b), max(a, b))


def link(d, s, i):
    a, b = s[i - 1], s[i]
    return window(d, 4 * a + s[(i + 1) % len(s)], 4 * b + s[i - 2])


def windows(t):
    return tuple(window(t[i] // 4, t[i - 1], t[i - 2]) for i in range(3))


def words(d):
    k = d + 4
    for s in it.product(C, repeat=k):
        if any(s[i] == 0 and (d == 0 or s[i - 1] == 0) for i in range(k)):
            continue
        if d == 0 and sum(x == 1 for x in s) > 2:
            continue
        if not 6 <= sum(s) <= 27 - k:
            continue
        if any(u[i:] + u[:i] < s for i in range(k) for u in (s, s[::-1])):
            continue
        yield s


def allstars():
    return [(d, s) for d in C for s in words(d)]


def faces(stars):
    alive = {link(d, s, i) for d, s in stars for i in range(len(s))}
    return [t for t in ALL if all(w in alive for w in windows(t))]


def profile(f, s):
    return (f, 12 - 2 * f + s, 16 + f - 2 * s, s)
