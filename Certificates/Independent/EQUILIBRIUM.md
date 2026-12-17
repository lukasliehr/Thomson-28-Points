# Equilibrium and polyhedron by integer intervals

The [independent program](candidate.py) reads the parameter centre and the
lower endpoint of the energy bracket as decimal strings from the reference
file. It also reads the table of 28 approximate points. All operations on
interval endpoints use Python integers in units of $10^{-200}$. Running
`python3 -B Certificates/Independent/candidate.py` from the repository root
requires only the standard library.

## A separate set of four equations

Let $x_i(u)$ be the normalized representatives and their images in the
[specified order](../Reference/local/README.md#equilibrium-and-geometry).
Set $f(u)=\sum_{i<j}|x_i(u)-x_j(u)|^{-1}$. The checker computes $f$,
$g=\nabla f$ and $H=\nabla^2 f$ simultaneously by second-order automatic
differentiation over real intervals. Products use the product rule twice.
For inverse square roots the scalar derivatives at $s>0$ are
$-s^{-3/2}/2$ and $3s^{-5/2}/4$.

For an endpoint $a/S$ with $S=10^{200}$ and $a>0$, the largest integer
below or equal to $S/\sqrt{a/S}$ is
$\operatorname{isqrt}(\lfloor S^3/a\rfloor)$. Reverse the endpoints
and add a unit to the upper bound. Ordinary products use the minimum
and maximum of the four endpoint products with outward division.

Use interval elimination on $H(m)$, where $m$ is the decimal centre,
requiring that all pivots avoid zero. It encloses the exact inverse $C$.
For $\epsilon=10^{-132}$ the tests give

$$
 \|Cg(m)\|_\infty<\epsilon/4,\qquad
 \sup_{\|u-m\|_\infty\le\epsilon}\|I-CH(u)\|_\infty<1/4 .
$$

Thus $u\mapsto u-Cg(u)$ maps the box into itself and has a unique fixed
point. This solves the four gradient equations. For either moving orbit,
varying its two parameters moves the representative in two linearly
independent tangent directions. Indeed the fixed coordinate of its
unnormalized row prevents any nonzero variation from being radial.
Rotations carry the representative variations to all twelve points.
The derivative of the restricted energy is therefore twelve times
the corresponding derivative at the representative alone. Vanishing
of both derivatives gives equilibrium at every point of that orbit.
A threefold stabilizer gives equilibrium on the fixed tetrahedron.

## Recovering the geometry

The calculation encloses the energy directly on the same box, checks all
84 coordinate errors and tests the oriented volume against every other
point for all $\binom{28}{3}=3276$ triples. For each triple it proves either
strict support or the presence of points strictly on both sides. The
[52 triples](faces.txt) are exactly the strictly supporting ones.
Their sides are precisely the 78 short chords and each occurs twice.

Only the original tetrahedron contributes pairs at squared distance $8/3$.
Any symmetry must permute these four points and is determined by their
images. All 24 tetrahedron symmetries arise from a coordinate permutation
and a sign pattern of product one. The twelve with even permutation preserve
the point set by construction. For each odd permutation and each allowed
sign pattern, the program verifies that the image of point 4 is separated
from all 28 points. Hence the full group consists of the twelve proper
rotations and the configuration is chiral.
