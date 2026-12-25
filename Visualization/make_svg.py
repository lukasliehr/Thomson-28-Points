#!/usr/bin/env python3
"""Writes thomson-28-minimizer.svg: the minimizer for 28 points, rotating about an axis of symmetry.

    python3 Visualization/make_svg.py

The picture is an animated SVG without scripts. It shows the configuration `X a₀ b₀ c₀ d₀` of `Showcase.lean`
with the decimal numbers rounded to fifteen places, which agrees with the minimizer up to 10^-14. The
configuration is mapped to itself by the rotation of 120 degrees about the axis through a vertex of the
tetrahedron, so the animation only stores a turn of 120 degrees and repeats it: every point then stands where
its image stood, and the picture is the same. Between the stored positions the browser interpolates. The
program uses the standard library of Python only. It follows the program of the same name in the repository
for 16 points.
"""
import itertools
import math
import os

# ---- the configuration ----------------------------------------------------------------------------
A, B = -0.726566192461831, 0.262542639769314     # the numbers `a₀`, `b₀`, `c₀`, `d₀` of Showcase.lean, rounded
C, D = 0.334946969428621, 0.116717632978859
SIGNS = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]            # the changes of two signs, and no change


def direction(x, y, z):
    """The point `direction x y z` of Showcase.lean."""
    r = math.sqrt(x * x + y * y + z * z)
    return (x / r, y / r, z / r)


X0 = [direction(*sg) for sg in SIGNS]                                 # the family `X` of Showcase.lean
for p in ((A, B, 1), (1, A, B), (B, 1, A), (C, 1, D), (D, C, 1), (1, D, C)):
    X0 += [direction(*(s * c for s, c in zip(sg, p))) for sg in SIGNS]
ENERGY = "310.492"                       # the minimal energy, rounded
N = len(X0)
assert N == 28
TETRA = [0, 1, 2, 3]                     # the vertices of the tetrahedron
FIRST = list(range(4, 16))               # the twelve images of the point in the direction (a, b, 1)
SECOND = list(range(16, 28))             # the twelve images of the point in the direction (c, 1, d)
ORBITS = [TETRA, FIRST, SECOND]
# the energy of these points is the minimal energy of the theorem, up to the rounding
assert abs(sum(1 / math.dist(p, q) for p, q in itertools.combinations(X0, 2)) - 310.49154235820185) < 1e-9


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def unit(a):
    n = math.sqrt(dot(a, a))
    return (a[0] / n, a[1] / n, a[2] / n)


def permutation(images):
    """The permutation of the points that a map of the configuration to itself induces, or None."""
    perm = []
    for q in images:
        j = min(range(N), key=lambda t: math.dist(q, X0[t]))
        if math.dist(q, X0[j]) > 1e-9:
            return None
        perm.append(j)
    return perm if sorted(perm) == list(range(N)) else None


def rotate(axis, angle, v):
    """The rotation of `v` by `angle` about the unit vector `axis` (formula of Rodrigues)."""
    c, s = math.cos(angle), math.sin(angle)
    k = cross(axis, v)
    d = dot(axis, v) * (1 - c)
    return tuple(c * v[i] + s * k[i] + d * axis[i] for i in range(3))


# the axis: the line through the first vertex of the tetrahedron; the rotation of 120 degrees about it maps the
# configuration to itself
POLE = TETRA[0]
AXIS = unit(X0[POLE])
THIRD_TURN = permutation([rotate(AXIS, 2 * math.pi / 3, v) for v in X0])
assert THIRD_TURN is not None and THIRD_TURN[POLE] == POLE
assert sorted(THIRD_TURN[i] for i in TETRA) == TETRA


def symmetry(k, s, t, p):
    """The map `symmetry k s t` of Showcase.lean, with the signs s and t."""
    return (s * p[-k % 3], t * p[(1 - k) % 3], s * t * p[(2 - k) % 3])


# the twelve rotations `symmetry k s t` of the tetrahedron map the configuration to itself: they have three
# orbits, the four vertices and two sets of twelve points
SYMMETRIES = [permutation([symmetry(k, s, t, v) for v in X0]) for k in range(3) for s in (1, -1) for t in (1, -1)]
assert all(perm is not None for perm in SYMMETRIES) and len({tuple(perm) for perm in SYMMETRIES}) == 12
assert THIRD_TURN in SYMMETRIES
for orbit in ORBITS:
    assert all({perm[i] for perm in SYMMETRIES} == set(orbit) for i in orbit)
# no reflection in a plane through the centre maps the configuration to itself
for i, j in itertools.combinations(range(N), 2):
    nrm = unit(sub(X0[i], X0[j]))
    assert permutation([sub(v, tuple(2 * dot(nrm, v) * c for c in nrm)) for v in X0]) is None

# coordinates in which the axis is vertical
E1 = unit(sub(X0[TETRA[1]], tuple(dot(X0[TETRA[1]], AXIS) * c for c in AXIS)))
E2 = cross(AXIS, E1)
BODY = [(dot(p, E1), dot(p, E2), dot(p, AXIS)) for p in X0]


def vertices(theta):
    """The 28 points after a rotation by `theta` about the axis."""
    c, s = math.cos(theta), math.sin(theta)
    return [(c * x - s * y, s * x + c * y, z) for x, y, z in BODY]


FACES = []                               # the 52 triangles of the convex hull, outward orientation
for a, b, c in itertools.combinations(range(N), 3):
    nrm = cross(sub(X0[b], X0[a]), sub(X0[c], X0[a]))
    side = [dot(nrm, sub(X0[q], X0[a])) for q in range(N) if q not in (a, b, c)]
    if all(x < -1e-9 for x in side):
        FACES.append((a, b, c))
    elif all(x > 1e-9 for x in side):
        FACES.append((a, c, b))
assert len(FACES) == 52
# they are the triangles of the list `triangles` of Showcase.lean
TRIANGLES = [(0, 7, 20), (0, 7, 24), (0, 9, 16), (0, 9, 24), (0, 14, 16), (0, 14, 20), (1, 6, 21), (1, 6, 25),
             (1, 8, 17), (1, 8, 25), (1, 15, 17), (1, 15, 21), (2, 5, 22), (2, 5, 26), (2, 11, 18), (2, 11, 26),
             (2, 12, 18), (2, 12, 22), (3, 4, 23), (3, 4, 27), (3, 10, 19), (3, 10, 27), (3, 13, 19),
             (3, 13, 23), (4, 11, 14), (4, 11, 27), (4, 14, 20), (4, 20, 23), (5, 10, 15), (5, 10, 26),
             (5, 15, 21), (5, 21, 22), (6, 9, 12), (6, 9, 25), (6, 12, 22), (6, 21, 22), (7, 8, 13), (7, 8, 24),
             (7, 13, 23), (7, 20, 23), (8, 13, 17), (8, 24, 25), (9, 12, 16), (9, 24, 25), (10, 15, 19),
             (10, 26, 27), (11, 14, 18), (11, 26, 27), (12, 16, 18), (13, 17, 19), (14, 16, 18), (15, 17, 19)]
assert sorted(tuple(sorted(f)) for f in FACES) == TRIANGLES

# the 78 edges
EDGES = sorted({tuple(sorted((f[k], f[(k + 1) % 3]))) for f in FACES for k in range(3)})
assert len(EDGES) == 78

# the list `edges` of Showcase.lean
PATTERN = [(0, 7), (0, 9), (0, 14), (0, 16), (0, 20), (0, 24), (1, 6), (1, 8), (1, 15), (1, 17), (1, 21),
           (1, 25), (2, 5), (2, 11), (2, 12), (2, 18), (2, 22), (2, 26), (3, 4), (3, 10), (3, 13), (3, 19),
           (3, 23), (3, 27), (4, 11), (4, 14), (4, 20), (4, 23), (4, 27), (5, 10), (5, 15), (5, 21), (5, 22),
           (5, 26), (6, 9), (6, 12), (6, 21), (6, 22), (6, 25), (7, 8), (7, 13), (7, 20), (7, 23), (7, 24),
           (8, 13), (8, 17), (8, 24), (8, 25), (9, 12), (9, 16), (9, 24), (9, 25), (10, 15), (10, 19), (10, 26),
           (10, 27), (11, 14), (11, 18), (11, 26), (11, 27), (12, 16), (12, 18), (12, 22), (13, 17), (13, 19),
           (13, 23), (14, 16), (14, 18), (14, 20), (15, 17), (15, 19), (15, 21), (16, 18), (17, 19), (20, 23),
           (21, 22), (24, 25), (26, 27)]
# the edges of the convex hull are these 78 pairs, the pairs of points with an inner product above 0.5: the
# vertices of the tetrahedron and the first twelve points have six neighbours, the other twelve have five
assert EDGES == sorted(PATTERN)
assert all((dot(X0[i], X0[j]) > 0.5) == ((i, j) in PATTERN) for i, j in itertools.combinations(range(N), 2))
DEGREE = [sum(1 for e in EDGES if v in e) for v in range(N)]
assert all(DEGREE[v] == (5 if v in SECOND else 6) for v in range(N))

# ---- the picture ----------------------------------------------------------------------------------
W, HEIGHT = 840, 440
CX, CY, RAD = 228, 212, 160              # the centre and the radius of the sphere in the picture
DIST = 6.0                               # the distance of the camera from the centre
ELEV = math.radians(19)                  # its elevation
START = math.radians(14)                 # the rotation of the first picture
BALL = 0.058                             # the radius of a point, in units of the sphere
STEPS = 24                               # stored positions per 120 degrees: every 5 degrees
DUR = "14s"                              # the time of a turn of 120 degrees

PAGE, INK, INK2, MUTED = "#f9f9f7", "#0b0b0b", "#52514e", "#6f6e69"
BLUE, GREEN, ORANGE = "#2a78d6", "#149a6b", "#d6842d"
EDGE, FACE, TINT, RIM = "#6f6e68", "#6a7f9e", "#8794a8", "#5b6b84"
COLOR = {i: color for color, orbit in zip((BLUE, GREEN, ORANGE), ORBITS) for i in orbit}
GRAD = {BLUE: "b", GREEN: "g", ORANGE: "o"}

FOCAL = RAD * math.sqrt(DIST * DIST - 1)                     # the sphere has the radius RAD
CAM = (math.cos(ELEV), 0.0, math.sin(ELEV))                  # the direction to the camera
RIGHT = (0.0, 1.0, 0.0)
UPV = (-math.sin(ELEV), 0.0, math.cos(ELEV))
LIGHT = (0.45, -0.55, 0.70)                                  # the direction to the light
LIGHT = tuple(c / math.sqrt(sum(x * x for x in LIGHT)) for c in LIGHT)


def smooth(x, lo, hi):
    t = min(1.0, max(0.0, (x - lo) / (hi - lo)))
    return t * t * (3 - 2 * t)


def project(p):
    """The place of a point in the picture, and the scale of lengths at this point."""
    s = FOCAL / (DIST - dot(p, CAM))
    return CX + s * dot(p, RIGHT), CY - s * dot(p, UPV), s


def frame(theta):
    """Everything that the picture shows for one rotation."""
    pts = vertices(theta)
    eye = tuple(DIST * c for c in CAM)
    xy = [project(p) for p in pts]
    # a point is in front if it lies on the side of the sphere that the camera sees
    front = [smooth(dot(p, CAM) - 1 / DIST, -0.035, 0.035) for p in pts]
    facing, shade = [], []
    for a, b, c in FACES:
        n = unit(cross(sub(pts[b], pts[a]), sub(pts[c], pts[a])))
        assert all(dot(n, sub(q, pts[a])) < 1e-9 for q in pts), "the faces are not the convex hull"
        centre = tuple((pts[a][k] + pts[b][k] + pts[c][k]) / 3 for k in range(3))
        facing.append(dot(n, unit(sub(eye, centre))))
        shade.append(max(0.0, dot(n, LIGHT)))
    return pts, xy, front, facing, shade


FRAMES = [frame(START + j * (2 * math.pi / 3) / STEPS) for j in range(STEPS + 1)]


def num(x, digits=1):
    s = f"{x:.{digits}f}"
    if "." in s:
        s = s.rstrip("0").rstrip(".")
    return "0" if s in ("-0", "") else s


def animate(attr, values):
    """An attribute with its first value, and the animation if the value changes."""
    if all(v == values[0] for v in values):
        return f' {attr}="{values[0]}"', ""
    return (f' {attr}="{values[0]}"',
            f'<animate attributeName="{attr}" dur="{DUR}" repeatCount="indefinite" values="{";".join(values)}"/>')


def element(tag, static, animated):
    attrs, anims = "", ""
    for attr, values in animated:
        a, b = animate(attr, values)
        attrs += a
        anims += b
    return f"<{tag}{static}{attrs}>{anims}</{tag}>" if anims else f"<{tag}{static}{attrs}/>"


def mix(color, other, t):
    a = [int(color[i:i + 2], 16) for i in (1, 3, 5)]
    b = [int(other[i:i + 2], 16) for i in (1, 3, 5)]
    return "#" + "".join(f"{round(x + (y - x) * t):02x}" for x, y in zip(a, b))


def faces():
    out = []
    for f, (a, b, c) in enumerate(FACES):
        pts = [" ".join(f"{num(fr[1][i][0])},{num(fr[1][i][1])}" for i in (a, b, c)) for fr in FRAMES]
        # a face that looks at the camera is shaded by the light, a face on the far side is faint
        op = [num(0.035 + smooth(fr[3][f], -0.04, 0.04) * (0.025 + 0.095 * fr[4][f]), 3) for fr in FRAMES]
        out.append(element("polygon", "", [("points", pts), ("fill-opacity", op)]))
    return out


def edges():
    out = []
    adjacent = {}
    for f, tri in enumerate(FACES):
        for i in range(3):
            adjacent.setdefault(frozenset((tri[i], tri[(i + 1) % 3])), []).append(f)
    for a, b in EDGES:
        fa = adjacent[frozenset((a, b))]
        assert len(fa) == 2
        ds, ops = [], []
        for pts, xy, front, facing, shade in FRAMES:
            (x1, y1, s1), (x2, y2, s2) = xy[a], xy[b]
            # the edge ends at the surfaces of its two points
            length = math.hypot(x2 - x1, y2 - y1)
            ux, uy = (x2 - x1) / length, (y2 - y1) / length
            t1, t2 = BALL * s1 * 0.92, BALL * s2 * 0.92
            ds.append(f"M{num(x1 + ux * t1)} {num(y1 + uy * t1)}L{num(x2 - ux * t2)} {num(y2 - uy * t2)}")
            # an edge is in front if one of its two faces looks at the camera
            vis = smooth(max(facing[fa[0]], facing[fa[1]]), -0.04, 0.04)
            ops.append(num(0.22 + 0.7 * vis, 2))
        out.append(element("path", "", [("d", ds), ("stroke-opacity", ops)]))
    return out


def points(layer):
    """The points of the far side (`layer` 0) or of the near side (`layer` 1).

    A point of the far side is drawn in a paler colour, as if seen through haze, and it is opaque. While
    a point passes the outline of the sphere, its near copy fades in over its far copy."""
    out = []
    for i in range(N):
        near = [fr[2][i] for fr in FRAMES]
        if layer:
            op = [num(v, 2) for v in near]
        else:
            op = ["1" if v < 0.98 else "0" for v in near]
        if all(v == "0" for v in op):
            continue
        cx = [num(fr[1][i][0]) for fr in FRAMES]
        cy = [num(fr[1][i][1]) for fr in FRAMES]
        r = [num(BALL * fr[1][i][2], 2) for fr in FRAMES]
        grad = GRAD[COLOR[i]] + ("" if layer else "f")
        out.append(element("circle", f' fill="url(#{grad})"', [("cx", cx), ("cy", cy), ("r", r), ("opacity", op)]))
    return out


HAZE = "#e7e8ea"                         # the colour towards which the far side fades


def gradient(name, color, haze=0.0):
    stops = [(0, mix(color, "#ffffff", 0.62)), (.45, color), (1, mix(color, "#000000", 0.38))]
    return (f'<radialGradient id="{name}" cx=".34" cy=".3" r=".8">'
            + "".join(f'<stop offset="{num(o, 2)}" stop-color="{mix(c, HAZE, haze)}"/>' for o, c in stops)
            + "</radialGradient>")


TX = 506                                 # the left edge of the text


def legend(y, color, text):
    return (f'<circle cx="{TX + 6}" cy="{y - 5}" r="5.5" fill="url(#{GRAD[color]})"/>'
            f'<text x="{TX + 23}" y="{y}">{text}</text>')


def check_loop():
    """After 120 degrees the picture is the first picture: every point stands where its image stood."""
    first, last = FRAMES[0], FRAMES[-1]
    tol = 1e-6
    turn = None
    for perm in (THIRD_TURN, [THIRD_TURN.index(i) for i in range(N)]):
        if all(abs(u - v) < tol for i in range(N) for u, v in zip(last[1][i], first[1][perm[i]])):
            turn = perm
    assert turn is not None
    for i in range(N):
        j = turn[i]
        assert COLOR[i] == COLOR[j]
        assert abs(last[2][i] - first[2][j]) < tol
    index = {frozenset(f): k for k, f in enumerate(FACES)}
    for f, tri in enumerate(FACES):
        g = index[frozenset(turn[i] for i in tri)]
        assert abs(last[3][f] - first[3][g]) < tol and abs(last[4][f] - first[4][g]) < tol
    assert {frozenset((turn[i], turn[j])) for i, j in EDGES} == {frozenset(e) for e in EDGES}


def svg():
    font = "Inter,system-ui,-apple-system,'Segoe UI',Helvetica,Arial,sans-serif"
    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {HEIGHT}" width="{W}" height="{HEIGHT}" '
        f'font-family="{font}" role="img" aria-labelledby="t d">',
        '<title id="t">The minimizer for 28 points: a polyhedron with 52 triangular faces</title>',
        '<desc id="d">Twenty-eight points on the unit sphere, rotating about the axis through a vertex of a regular '
        'tetrahedron: the four vertices of the tetrahedron and two sets of twelve points, each of which consists of '
        f'the images of one point under the rotations of the tetrahedron. Its Coulomb energy {ENERGY} is the '
        'minimum for 28 points.</desc>',
        "<defs>",
        gradient("b", BLUE), gradient("g", GREEN), gradient("o", ORANGE),
        gradient("bf", BLUE, 0.52), gradient("gf", GREEN, 0.52), gradient("of", ORANGE, 0.52),
        f'<radialGradient id="glass"><stop offset="0" stop-color="{TINT}" stop-opacity=".02"/>'
        f'<stop offset=".7" stop-color="{TINT}" stop-opacity=".05"/>'
        f'<stop offset=".92" stop-color="{RIM}" stop-opacity=".13"/>'
        f'<stop offset="1" stop-color="{RIM}" stop-opacity=".34"/></radialGradient>',
        '<radialGradient id="shine"><stop offset="0" stop-color="#fff" stop-opacity=".75"/>'
        '<stop offset=".5" stop-color="#fff" stop-opacity=".22"/>'
        '<stop offset="1" stop-color="#fff" stop-opacity="0"/></radialGradient>',
        '<radialGradient id="shadow"><stop offset="0" stop-color="#141a2a" stop-opacity=".19"/>'
        '<stop offset=".6" stop-color="#141a2a" stop-opacity=".06"/>'
        '<stop offset="1" stop-color="#141a2a" stop-opacity="0"/></radialGradient>',
        "</defs>",
        f'<rect x=".5" y=".5" width="{W - 1}" height="{HEIGHT - 1}" rx="14" fill="{PAGE}" stroke="{INK}" '
        'stroke-opacity=".1"/>',
        f'<ellipse cx="{CX}" cy="{CY + RAD + 25}" rx="{round(RAD * 0.8)}" ry="14" fill="url(#shadow)"/>',
        f'<circle cx="{CX}" cy="{CY}" r="{RAD}" fill="url(#glass)" stroke="{RIM}" stroke-opacity=".28"/>',
        "<g>", *points(0), "</g>",
        f'<g fill="{FACE}">', *faces(), "</g>",
        f'<g fill="none" stroke="{EDGE}" stroke-width="1.4" stroke-linecap="round">',
        *edges(), "</g>",
        "<g>", *points(1), "</g>",
        f'<ellipse cx="{CX - 64}" cy="{CY - 86}" rx="54" ry="29" transform="rotate(-38 {CX - 64} {CY - 86})" '
        'fill="url(#shine)"/>',
        # the text, in the manner of the page lukasliehr.github.io/energy-minimization
        f'<text x="{TX}" y="92" font-size="13" fill="{MUTED}">Thomson problem for 28 points</text>',
        f'<text font-size="23" font-weight="600" fill="{INK}" letter-spacing="-.35">'
        f'<tspan x="{TX}" y="124">Polyhedron with</tspan><tspan x="{TX}" y="152">52 triangular faces</tspan></text>',
        f'<g font-size="14" fill="{INK2}">',
        legend(196, BLUE, "Four vertices of a regular tetrahedron"),
        legend(224, GREEN, "An orbit of its twelve rotations"),
        legend(252, ORANGE, "A second orbit of its twelve rotations"),
        "</g>",
        f'<line x1="{TX}" y1="280" x2="{W - 44}" y2="280" stroke="{INK}" stroke-opacity=".1"/>',
        f'<text x="{TX}" y="310" font-size="12" fill="{MUTED}">Minimal Coulomb energy</text>',
        f'<text x="{TX}" y="344" font-size="27" font-weight="600" fill="{INK}" letter-spacing="-.5">{ENERGY}</text>',
        "</svg>",
    ]
    return "\n".join(parts) + "\n"


if __name__ == "__main__":
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "thomson-28-minimizer.svg")
    check_loop()
    text = svg()
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)
    print(path, len(text.encode()), "bytes")
