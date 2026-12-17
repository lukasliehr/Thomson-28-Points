"""Write the rotating N=28 hull using only the Python standard library."""

from collections import Counter
from itertools import combinations
from math import cos, dist, pi, sin, sqrt
from pathlib import Path
from xml.etree import ElementTree as ET

HERE = Path(__file__).resolve().parent
TABLE = HERE.parent / "Certificates/Reference/local/candidate.txt"
points = [tuple(map(float, s.split())) for s in TABLE.read_text().splitlines()]
orbit = [0] * 4 + [1] * 12 + [2] * 12
colors = ["#d77b1a", "#068b7d", "#3b61c9"]
count = 72
eye = 5.8
radius = 168
cx, cy = 226, 211


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b, strict=True))


def cross(a, b):
    return tuple(a[i - 2] * b[i - 1] - a[i - 1] * b[i - 2] for i in range(3))


def unit(a):
    s = sqrt(dot(a, a))
    return tuple(t / s for t in a)


def sat(x):
    return min(1, max(0, x))


def geometry():
    faces = []
    edges = Counter()
    for i, j, k in combinations(range(28), 3):
        a, b, c = points[i], points[j], points[k]
        v = unit(cross(sub(b, a), sub(c, a)))
        if dot(v, a) < 0:
            v = tuple(-t for t in v)
        if all(
            dot(sub(p, a), v) < -1e-10
            for l, p in enumerate(points)
            if l not in (i, j, k)
        ):
            faces.append(((i, j, k), v))
            edges.update(combinations((i, j, k), 2))
    assert len(faces) == 52 and len(edges) == 78 and set(edges.values()) == {2}
    assert [sum(i in e for e in edges) for i in range(28)] == [6] * 16 + [5] * 12
    assert set(edges) == {
        (i, j)
        for i, j in combinations(range(28), 2)
        if dist(points[i], points[j]) < 0.9
    }
    return dict(faces), sorted(edges)


axis = unit((1, 1, 1))
east = unit((1, -1, 0))
south = cross(axis, east)
faces, edges = geometry()


def frame(k):
    angle = pi * (0.075 + 2 * k / (3 * count))
    tilt = pi * 0.093

    def rotate(p):
        a, b, z = dot(p, east), dot(p, south), dot(p, axis)
        x = a * cos(angle) - b * sin(angle)
        depth = a * sin(angle) + b * cos(angle)
        return x, z * cos(tilt) - depth * sin(tilt), depth * cos(tilt) + z * sin(tilt)

    projected = []
    for p in points:
        x, y, z = rotate(p)
        zoom = radius * sqrt(eye**2 - 1) / (eye - z)
        projected.append(
            (cx + zoom * x, cy - zoom * y, 0.045 * zoom, sat(0.5 + 7 * (z - 1 / eye)))
        )
    front = {e: 0 for e in edges}
    shade = {}
    for f, normal in faces.items():
        x, y, z = rotate(normal)
        towards = sat((z - dot(points[f[0]], normal) / eye) * 18)
        ambient = sat(0.71 * y - 0.46 * x + 0.52 * z)
        shade[f] = towards * (0.34 - 0.31 * ambient)
        for e in combinations(f, 2):
            front[e] = max(front[e], towards)
    return projected, shade, front


frames = [frame(k) for k in range(count + 1)]


def check_loop():
    # A turn by 120 degrees around (1,1,1) acts by a cyclic coordinate shift.
    rotation = []
    for i, (x, y, z) in enumerate(points):
        (match,) = [j for j, p in enumerate(points) if dist((z, x, y), p) < 1e-13]
        rotation.append(match)
        assert orbit[match] == orbit[i]
        assert dist(frames[0][0][match], frames[-1][0][i]) < 1e-9
    for c, groups in [(1, faces), (2, edges)]:
        for f in groups:
            key = tuple(sorted(rotation[i] for i in f))
            assert abs(frames[0][c][key] - frames[-1][c][f]) < 1e-9
    energy = sum(1 / dist(x, y) for x, y in combinations(points, 2))
    assert abs(energy - 310.49154235820185) < 1e-10


def add(parent, name, **kw):
    return ET.SubElement(
        parent, name, {k.replace("_", "-"): str(v) for k, v in kw.items()}
    )


def decimal(x):
    return f"{x:.2f}".rstrip("0").rstrip(".")


def animate(node, key, items):
    strings = [v if isinstance(v, str) else decimal(v) for v in items]
    node.set(key, strings[0])
    if len(set(strings)) > 1:
        add(
            node,
            "animate",
            attributeName=key,
            values=";".join(strings),
            dur="14s",
            repeatCount="indefinite",
        )


def render():
    svg = ET.Element(
        "svg",
        xmlns="http://www.w3.org/2000/svg",
        width="864",
        height="440",
        viewBox="0 0 864 440",
        role="img",
    )
    add(svg, "title").text = "The Thomson minimizer for 28 points"
    add(
        svg, "desc"
    ).text = "The convex hull rotates about a threefold axis. Gold, teal and blue mark the three orbits of the tetrahedral rotation group."
    defs = add(svg, "defs")
    for j, c in enumerate(colors):
        grad = add(defs, "radialGradient", id=f"orbit{j}", cx=".31", cy=".22", r=".83")
        for at, ink in [(0, "#ffffff"), (0.37, c), (0.78, c), (1, "#162b40")]:
            add(grad, "stop", offset=at, stop_color=ink)
    grad = add(defs, "radialGradient", id="sphere", cx=".34", cy=".27", r=".8")
    for at, ink in [(0, "#fcfeff"), (0.72, "#e5edf5"), (1, "#c4d2e0")]:
        add(grad, "stop", offset=at, stop_color=ink)
    grad = add(defs, "radialGradient", id="ground")
    for at, op in [(0, ".20"), (1, 0)]:
        add(grad, "stop", offset=at, stop_color="#264561", stop_opacity=op)
    add(
        svg,
        "rect",
        x=".6",
        y=".6",
        width="862.8",
        height="438.8",
        rx=14,
        fill="#f9fbfd",
        stroke="#d9e2eb",
    )
    add(svg, "ellipse", cx=cx, cy=401, rx=144, ry=14, fill="url(#ground)")
    add(svg, "circle", cx=cx, cy=cy, r=radius, fill="url(#sphere)", stroke="#a2b7c9")

    def vertices(visible):
        for i in range(len(points)):
            samples = [p[i] for p, _, _ in frames]
            opacity = [v if visible else 0.28 * (1 - v) for x, y, r, v in samples]
            if max(opacity) == 0:
                continue
            ball = add(svg, "circle", fill=f"url(#orbit{orbit[i]})")
            for j, key in enumerate(("cx", "cy", "r")):
                animate(ball, key, (p[j] for p in samples))
            animate(ball, "opacity", opacity)

    vertices(False)

    def path(labels):
        return [
            " ".join(decimal(f[i][0]) + "," + decimal(f[i][1]) for i in labels)
            for f, _, _ in frames
        ]

    panels = add(svg, "g", fill="#5a7794")
    for f in faces:
        panel = add(panels, "polygon")
        animate(panel, "points", path(f))
        animate(panel, "opacity", (s[f] for _, s, _ in frames))
    links = add(
        svg,
        "g",
        stroke="#334f69",
        stroke_width=1.5,
        stroke_linecap="round",
        fill="none",
    )
    for e in edges:
        line = add(links, "polyline")
        animate(line, "points", path(e))
        animate(line, "opacity", (0.10 + 0.66 * h[e] for _, _, h in frames))
    vertices(True)

    text = add(svg, "g", font_family="DejaVu Sans,Arial,sans-serif", fill="#172e44")

    def label(y, string, size=15, x=457, color="#172e44", weight=400):
        add(
            text, "text", x=x, y=y, font_size=size, fill=color, font_weight=weight
        ).text = string

    label(64, "Thomson problem for 28 points", 15, color="#51677b")
    label(108, "Tetrahedral symmetry", 26, weight=700)
    label(138, "78 edges and 52 triangular faces", 16, color="#445970")
    for i, (name, degree) in enumerate(
        [("4 vertices", 6), ("12 vertices", 6), ("12 vertices", 5)]
    ):
        y = 189 + 34 * i
        add(text, "circle", cx=465, cy=y - 5, r=7.6, fill=f"url(#orbit{i})")
        label(y, name, 16, x=485)
        label(y, f"{degree} neighbours each", 15, x=627, color="#445970")
    add(svg, "line", x1=457, y1=294, x2=809, y2=294, stroke="#cedbe7")
    label(331, "Minimum Coulomb energy", 14, color="#51677b")
    label(371, "310.491542358…", 27, weight=700)
    ET.indent(svg, space="  ")
    return ET.tostring(svg, encoding="unicode") + "\n"


if __name__ == "__main__":
    check_loop()
    dest = HERE / "thomson-28-minimizer.svg"
    dest.write_text(render(), encoding="utf-8")
    print(
        "Verified 28 vertices, 78 edges, 52 supporting triangles and one 120-degree loop."
    )
