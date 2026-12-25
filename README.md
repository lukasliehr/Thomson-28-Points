# The Thomson problem for 28 points

> This repository is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**, led by Henry Cohn, Javier Gómez-Serrano, Liudmyla Kryvonos, Lukas Liehr, and Mitchell A. Taylor. The project homepage [lean-geometry.com](https://lean-geometry.com) provides links to various other repositories associated with the project.

This repository contains a Lean 4 formalization of the solution of the Thomson problem for
$N=28$ points on the sphere $S^2$. The main theorem says that the Coulomb energy has a minimizer,
that the minimizer is unique up to orthogonal transformations and relabelling of the points, that
it consists of the four vertices of a regular tetrahedron and of the images of two further points
under the twelve rotations of the tetrahedron, that its symmetry group is the rotation group $T$ of
the tetrahedron, that its convex hull is a polyhedron with 78 edges and 52 triangular faces, and
where it lies: the minimizer is determined by four numbers, which are given up to $10^{-100}$, and
the minimal energy is given up to $10^{-100}$.

Two parts of the theorem describe the shape of the minimizer. The first is its symmetry group $T$,
which consists of twelve rotations: the identity, the rotations by $\pi$ about three perpendicular
axes, and the rotations by $2\pi/3$ and $4\pi/3$ about the four axes through the vertices of the
tetrahedron. These twelve map the minimizer onto itself, and no other orthogonal transformation
does. In particular no reflection does, so that the minimizer is chiral: its mirror image is a
minimizer that does not arise from it by a rotation. The points are three orbits of the group: the
four vertices of the tetrahedron and two sets of twelve points. The second part is the polyhedron:
the points are the vertices of a convex polyhedron with 78 edges and 52 faces, all of which are
triangles, and the theorem lists the edges and the faces. The four vertices of the tetrahedron and
the points of the first set of twelve have six neighbours, and the points of the second set have
five. The Lean code proves one more statement, which is not part of the main theorem: the edges join
the pairs of points at a distance of less than $0.814$, an angular distance of less than 49°, and
every other pair has a distance of more than $1.062$ and is more than 64° apart.

![The minimizer for 28 points on the unit sphere, rotating about an axis through a vertex of the tetrahedron.](Visualization/thomson-28-minimizer.svg)

## Preliminaries

For a configuration $Y=(y_0,\ldots,y_{27})$ of distinct points on $S^2$ let

```math
E(Y)=\sum_{0\le i\lt j\le 27}\frac{1}{\lVert y_i-y_j\rVert}.
```

For real numbers $a,b,c,d$ let $X(a,b,c,d)=(x_0,\ldots,x_{27})$ be the following twenty-eight points
of $S^2$. Each point is given by its direction: the point is the vector of the table divided by its
length.

| Points | Directions |
| --- | --- |
| $x_0,\ldots,x_3$ | $(1,1,1)$, $(1,-1,-1)$, $(-1,1,-1)$, $(-1,-1,1)$ |
| $x_4,\ldots,x_7$ | $(a,b,1)$, $(a,-b,-1)$, $(-a,b,-1)$, $(-a,-b,1)$ |
| $x_8,\ldots,x_{11}$ | $(1,a,b)$, $(1,-a,-b)$, $(-1,a,-b)$, $(-1,-a,b)$ |
| $x_{12},\ldots,x_{15}$ | $(b,1,a)$, $(b,-1,-a)$, $(-b,1,-a)$, $(-b,-1,a)$ |
| $x_{16},\ldots,x_{19}$ | $(c,1,d)$, $(c,-1,-d)$, $(-c,1,-d)$, $(-c,-1,d)$ |
| $x_{20},\ldots,x_{23}$ | $(d,c,1)$, $(d,-c,-1)$, $(-d,c,-1)$, $(-d,-c,1)$ |
| $x_{24},\ldots,x_{27}$ | $(1,d,c)$, $(1,-d,-c)$, $(-1,d,-c)$, $(-1,-d,c)$ |

The first four points are the vertices of a regular tetrahedron. The next twelve arise from the
point in the direction $(a,b,1)$, and the last twelve from the point in the direction $(c,1,d)$, by
the cyclic permutations of the coordinates and by changes of the signs of two coordinates. These
twelve maps, the identity among them, are the rotations of the tetrahedron: for $k=0,1,2$ and signs
$\sigma,\tau\in\lbrace 1,-1\rbrace$ let

```math
S_{k,\sigma,\tau}(p_1,p_2,p_3)=(\sigma\,p_{1-k},\ \tau\,p_{2-k},\ \sigma\tau\,p_{3-k}),
```

where the indices are taken modulo $3$. Let

```math
\begin{aligned}
a_0&=-0.72656619246183110199877872610426196182533457761909\\
&\qquad\,\,\,\,\,\,77135853464721962132188726610631638789965855434248,\\
b_0&=0.26254263976931437781412113328989297806090334634633\\
&\qquad\,\,69265608561438095793487385033547846278432398773434,\\
c_0&=0.33494696942862055937468216923662422480492106513727\\
&\qquad\,\,77625439006790949719717165754482735238172525121482,\\
d_0&=0.11671763297885855123892061357407532962690169448379\\
&\qquad\,\,29436024111204678033468213716357635837514943683225,\\
E_0&=310.49154235820184904127783508071688211016217126957419\\
&\qquad\,\,\,\,\,\,\,29934570716111897230427383299656746852951042844697.
\end{aligned}
```

The two lines of digits of each number are one number with 100 decimal places.

## Formalized theorem

**Theorem.** There exist real numbers $a,b,c,d$ with

```math
a_0\lt a\lt a_0+10^{-100},\quad b_0\lt b\lt b_0+10^{-100},\quad c_0\lt c\lt c_0+10^{-100},\quad d_0\lt d\lt d_0+10^{-100}
```

such that the configuration $X=X(a,b,c,d)$ has the following properties:

1. The point $(a,b,c,d)$ is the only critical point of the energy near these numbers: it is the only
   point $(s,t,u,v)$ of the box
   $[-0.727,-0.726]\times[0.262,0.263]\times[0.334,0.335]\times[0.116,0.117]$ at which the four
   partial derivatives of the function $(s,t,u,v)\mapsto E(X(s,t,u,v))$ vanish.
2. $X$ consists of 28 distinct points of $S^2$. Every configuration $Y$ of 28 distinct points on
   $S^2$ satisfies $E(Y)\ge E(X)$, with equality if and only if $Y$ arises from $X$ by an
   orthogonal transformation and a relabelling of the points.
3. The symmetry group of $X$ is the rotation group $T$ of the tetrahedron: the twelve rotations
   $S_{k,\sigma,\tau}$ map the set $\lbrace x_0,\ldots,x_{27}\rbrace$ onto itself, and they are the
   only orthogonal transformations of $\mathbb{R}^3$ with this property.
4. The convex hull of $X$ is a polyhedron with 28 vertices, 78 edges and 52 triangular faces. Its
   faces are the triangles with the corners $x_i,x_j,x_k$ for the 52 triples $(i,j,k)$ below, and
   its edges are the 78 sides of these triangles. Precisely: if a plane has all points of $X$ on
   one side and contains at least one of them, then the points of $X$ in the plane are a single
   point, or the two end points of an edge, or the three corners of a face; and every point, every
   edge and every face arises from such a plane.
5. The minimal energy satisfies $E_0\lt E(X)\lt E_0+10^{-100}$.

The 52 triples of the faces are

```math
\begin{gathered}
(0,7,20),\ (0,7,24),\ (0,9,16),\ (0,9,24),\ (0,14,16),\ (0,14,20),\ (1,6,21),\\
(1,6,25),\ (1,8,17),\ (1,8,25),\ (1,15,17),\ (1,15,21),\ (2,5,22),\ (2,5,26),\\
(2,11,18),\ (2,11,26),\ (2,12,18),\ (2,12,22),\ (3,4,23),\ (3,4,27),\ (3,10,19),\\
(3,10,27),\ (3,13,19),\ (3,13,23),\ (4,11,14),\ (4,11,27),\ (4,14,20),\ (4,20,23),\\
(5,10,15),\ (5,10,26),\ (5,15,21),\ (5,21,22),\ (6,9,12),\ (6,9,25),\ (6,12,22),\\
(6,21,22),\ (7,8,13),\ (7,8,24),\ (7,13,23),\ (7,20,23),\ (8,13,17),\ (8,24,25),\\
(9,12,16),\ (9,24,25),\ (10,15,19),\ (10,26,27),\ (11,14,18),\ (11,26,27),\ (12,16,18),\\
(13,17,19),\ (14,16,18),\ (15,17,19).
\end{gathered}
```

The first property determines $a,b,c,d$. The digits of $b_0,c_0,d_0$ are the first 100 decimal places
of $b,c,d$, and $a_0$ is the negative number $a$ rounded down to 100 decimal places. By the second
property every minimizer arises from $X$ by an orthogonal transformation $U$ and a relabelling. So
its symmetry group consists of the twelve transformations $USU^{-1}$, where $S$ runs through the
symmetry group of $X$, and its convex hull is a polyhedron with the same edges and faces after the
relabelling. By the fifth property the digits of $E_0$ are the first 100 decimal places of the
minimal energy.

`thomson_28_points` is the Lean formulation of this theorem. The following declaration is from
[Showcase.lean](Showcase.lean), which contains all definitions that the statement uses and imports
only Mathlib.

```lean
theorem thomson_28_points :
    ∃ a b c d : ℝ,
      a₀ < a ∧ a < a₀ + 1 / 10 ^ 100 ∧ b₀ < b ∧ b < b₀ + 1 / 10 ^ 100 ∧
      c₀ < c ∧ c < c₀ + 1 / 10 ^ 100 ∧ d₀ < d ∧ d < d₀ + 1 / 10 ^ 100 ∧
      (∀ s t u v, IsCriticalPoint s t u v ↔ s = a ∧ t = b ∧ u = c ∧ v = d) ∧
      IsUniqueMinimizer (X a b c d) ∧
      HasSymmetryGroupT (X a b c d) ∧
      IsPolyhedron (X a b c d) ∧
      E₀ < E (X a b c d) ∧ E (X a b c d) < E₀ + 1 / 10 ^ 100
```

The configuration and the first property are the following definitions of the same file. Here
`!₂[x, y, z]` is the vector with the coordinates $(x,y,z)$, `![x₀, …, x₂₇]` is the family with these
entries, and `HasDerivAt f 0 a` says that the function `f` has the derivative $0$ at `a`.

```lean
def direction (x y z : ℝ) : Point :=
  (1 / √(x ^ 2 + y ^ 2 + z ^ 2)) • !₂[x, y, z]

def X (a b c d : ℝ) : Fin 28 → Point :=
  ![direction 1 1 1, direction 1 (-1) (-1), direction (-1) 1 (-1), direction (-1) (-1) 1,
    direction a b 1, direction a (-b) (-1), direction (-a) b (-1), direction (-a) (-b) 1,
    direction 1 a b, direction 1 (-a) (-b), direction (-1) a (-b), direction (-1) (-a) b,
    direction b 1 a, direction b (-1) (-a), direction (-b) 1 (-a), direction (-b) (-1) a,
    direction c 1 d, direction c (-1) (-d), direction (-c) 1 (-d), direction (-c) (-1) d,
    direction d c 1, direction d (-c) (-1), direction (-d) c (-1), direction (-d) (-c) 1,
    direction 1 d c, direction 1 (-d) (-c), direction (-1) d (-c), direction (-1) (-d) c]

def IsCriticalPoint (a b c d : ℝ) : Prop :=
  (-0.727 ≤ a ∧ a ≤ -0.726) ∧ (0.262 ≤ b ∧ b ≤ 0.263) ∧
    (0.334 ≤ c ∧ c ≤ 0.335) ∧ (0.116 ≤ d ∧ d ≤ 0.117) ∧
    HasDerivAt (fun s => E (X s b c d)) 0 a ∧ HasDerivAt (fun t => E (X a t c d)) 0 b ∧
    HasDerivAt (fun u => E (X a b u d)) 0 c ∧ HasDerivAt (fun v => E (X a b c v)) 0 d
```

The third and the fourth property are the following definitions. In the first two `signs` is the
list of the two signs $1$ and $-1$, `symmetry k s t` is the map $S_{k,\sigma,\tau}$ for the signs
`signs s` and `signs t`, and `IsSymmetry f Z` says that `f` maps the set of the points of `Z` onto
itself. In the other two `edges` and `triangles` are the lists of the 78 pairs and of the 52
triples, and `inner ℝ u p` is the inner product. Lean numbers the points from 0 to 27, as above,
and the coordinates from 0 to 2.

```lean
def symmetry (k : Fin 3) (s t : Fin 2) (p : Point) : Point :=
  !₂[signs s * p (0 - k), signs t * p (1 - k), signs s * signs t * p (2 - k)]

def HasSymmetryGroupT (Z : Fin 28 → Point) : Prop :=
  (∀ k s t, IsSymmetry (symmetry k s t) Z) ∧
    ∀ U : Point ≃ₗᵢ[ℝ] Point, IsSymmetry U Z → ∃ k s t, ⇑U = symmetry k s t

def IsFace (Z : Fin 28 → Point) (S : Set (Fin 28)) : Prop :=
  S.Nonempty ∧ ∃ (u : Point) (c : ℝ), u ≠ 0 ∧
    ∀ i, inner ℝ u (Z i) ≤ c ∧ (inner ℝ u (Z i) = c ↔ i ∈ S)

def IsPolyhedron (Z : Fin 28 → Point) : Prop :=
  ∀ S : Set (Fin 28), IsFace Z S ↔
    (∃ i, S = {i}) ∨ (∃ i j, (i, j) ∈ edges ∧ S = {i, j}) ∨
      (∃ i j k, (i, j, k) ∈ triangles ∧ S = {i, j, k})
```

<table><tr><td>

**Dependencies:** The proof of `thomson_28_points` in
[Showcase_WithProofs.lean](Showcase_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither
`native_decide` nor `sorry`.

</td></tr></table>

## The ideas of the proof

The energy has a global minimizer $Y$, by compactness. The proof shows in two halves that $Y$ is $X$
up to an orthogonal transformation and a relabelling: the convex hull of $Y$ has the combinatorial
structure of the convex hull of $X$ and lies close to it, and near $X$ there is no other
configuration in equilibrium with an energy that is at most $E(X)$.

* **Distances.** Lower bounds for sums over all pairs of points, which come from spherical harmonics,
  are combined with the equations of equilibrium that every minimizer satisfies. They show that any
  two points of $Y$ have a distance of more than $0.562$, that every supporting plane of the convex
  hull has a distance of more than $0.838$ from the centre, and that two points at a distance of at
  most $0.9$ are always joined by an edge of the convex hull.
* **The convex hull as a triangulation.** The convex hull of $Y$, with its faces cut into triangles
  where necessary, is a triangulation of the sphere with 28 vertices, 78 edges and 52 faces. Its
  edges have a length of at most $1.0915$, every cycle of three edges bounds a face, and every vertex
  has at least four neighbours.
* **An energy bound for a triangulation.** For a fixed triangulation the energy is at least a sum
  over the faces, in which the term of a face depends only on its three sides. The angles at every
  vertex add up to $2\pi$, and multipliers for these equations and for the harmonic sums make the
  bound strong enough. The terms are bounded from below on a grid.
* **Classes of triangulations.** Let $n_4$ and $n_7$ be the numbers of the vertices with four and
  with seven neighbours. The bound excludes every triangulation with a vertex that has eight or more
  neighbours, and all pairs $(n_4,n_7)$ except the sixteen with $n_4\le3$ and $n_7\le3$. For eight of
  these sixteen classes it also gives every vertex a price that depends on the degrees of its
  neighbours, and it limits the sum of the prices.
* **The search.** A search builds the triangulations of the sixteen classes face by face and leaves a
  branch as soon as its prices exceed the limit. Lean does not trust the program that found the steps:
  the kernel repeats every step. There are 153 million steps, 113 million of them in the six hardest
  classes. A quick test, the energy bound with data that depend only on one of nine labels of each
  vertex, excludes most of the triangulations that the search completes; it leaves 5,031.
* **Single triangulations.** For each of the 5,031 except six, a bound of its own shows that it
  cannot belong to a minimizer. One of the six is the triangulation of $X$. For the other five the
  ranges of the edge lengths are divided into 182 pieces, and the energy bound excludes every piece.
* **The neighbourhood of $X$.** If $Y$ has the triangulation of $X$, then 373 pieces of the same kind
  show that $Y$ is close to $X$: after a relabelling, the squares of the differences between the
  inner products $\langle y_i,y_j\rangle$ and $\langle x_i,x_j\rangle$ have a sum of at most $1.75$
  over all pairs. In this neighbourhood the energies are compared directly: an orthogonal map aligns
  the two configurations, the equations of equilibrium of both give a formula for $E(Y)-E(X)$ as a
  sum over the pairs of points, and a certificate with one positive semidefinite matrix of order 252
  shows that the sum is positive unless $Y$ and $X$ are congruent.
* **The configuration $X$.** On the box of the first property the energy is a strongly convex
  function of the four parameters. So it has only one critical point there, and interval arithmetic
  with integers gives the 100 decimal places. The symmetry group and the faces of the polyhedron
  follow from finite computations of the same kind.

The finite parts are certificates: exact data on which the Lean kernel evaluates a checker, with a
theorem that derives the mathematical statement from an accepted check.
[AnalyticArguments](AnalyticArguments) contains the complete proof.

## Lean entry points

- [Showcase.lean](Showcase.lean): the definitions and the statement of the theorem, with `sorry`
  in place of the proof. Mathlib is its only import.
- [Showcase_WithProofs.lean](Showcase_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms. The lemmas before the
  theorem translate the definitions of the statement into those of the library `T28`: `X_eq` and
  `E_eq` for the configuration and the energy, `isCriticalPoint_iff` for the critical point,
  `hasSymmetryGroupT` for the symmetry group and `isPolyhedron` for the polyhedron.
- [LeanCode/T28/End.lean](LeanCode/T28/End.lean): the end of the proof. `T28.thomson28` is the
  theorem without the polyhedron, in the notation of the library; its statement `T28.Thm28` is in
  [LeanCode/T28/Main.lean](LeanCode/T28/Main.lean).
- [LeanCode/T28/Interface.lean](LeanCode/T28/Interface.lean) and
  [LeanCode/T28/Basics.lean](LeanCode/T28/Basics.lean): the statements on the distances and on the
  convex hull of a minimizer, named `T28.S07` to `T28.S24c`, and most of their proofs. The least
  distance and the common neighbours are in [LeanCode/T28/TwoS07.lean](LeanCode/T28/TwoS07.lean) and
  [LeanCode/T28/TwoS09.lean](LeanCode/T28/TwoS09.lean).
- [LeanCode/T28/FaceHull.lean](LeanCode/T28/FaceHull.lean): the energy bound for a triangulation
  (`T28.Face.hull_bound`).
- [LeanCode/T28/EightDeg.lean](LeanCode/T28/EightDeg.lean): no vertex has more than seven neighbours
  (`T28.C8.deg_le`).
- [LeanCode/T28/GenPlan.lean](LeanCode/T28/GenPlan.lean): the classes $(n_4,n_7)$. `T28.Gen.hull`
  says that the convex hull of every minimizer is the triangulation of $X$; it combines the excluded
  classes, ten of the sixteen searches, and two statements that are proved in the next two files.
- [LeanCode/T28/GenWRestK.lean](LeanCode/T28/GenWRestK.lean) and
  [LeanCode/T28/GenFive.lean](LeanCode/T28/GenFive.lean): the six hardest classes contain no
  minimizer (`T28.GenW.restK`), and the five triangulations that compete with the one of $X$ are
  impossible (`T28.Gen.left5`).
- [LeanCode/T28/CovEnd.lean](LeanCode/T28/CovEnd.lean): a minimizer with the triangulation of $X$
  lies near $X$ (`T28.Cov.snear_all`).
- [LeanCode/T28/RefCompare.lean](LeanCode/T28/RefCompare.lean) and
  [LeanCode/T28/RefCompareB.lean](LeanCode/T28/RefCompareB.lean): uniqueness near $X$. A configuration
  in equilibrium that lies near $X$ has a larger energy or is congruent to $X$
  (`T28.Ref.Compare`, proved in `T28.Ref.compareB`).
- [LeanCode/T28/RefMain.lean](LeanCode/T28/RefMain.lean) and
  [LeanCode/T28/RefRoot.lean](LeanCode/T28/RefRoot.lean): the critical point with the 100 decimal
  places of $a,b,c,d$ and the energy (`T28.S06_proof`) and its uniqueness
  (`T28.Ref.critical_unique`).
- [LeanCode/T28/Minimizer.lean](LeanCode/T28/Minimizer.lean) and
  [LeanCode/T28/Stationary.lean](LeanCode/T28/Stationary.lean): existence of a minimizer
  (`T28.exists_minimizer`) and the equations of equilibrium at a minimizer
  (`T28.stationary_of_minimizes`).
- [LeanCode/T28/RefGroup.lean](LeanCode/T28/RefGroup.lean): the symmetry group. The twelve rotations
  permute the points (`T28.Ref.sym_preserves`), and no further orthogonal transformation does
  (`T28.Critical.symmetries`).
- [LeanCode/T28/ShapePolyhedron.lean](LeanCode/T28/ShapePolyhedron.lean): the polyhedron.
  `T28.Shape.polyhedron` proves the statement on the faces for all $a,b,c,d$ in the box of the first
  property. It uses no certificate.
- [comparator.json](comparator.json): Comparator configuration for the theorem and its
  definitions in the two showcase files.

## Repository layout

| Path | Contents |
| --- | --- |
| [Showcase.lean](Showcase.lean) | The statement of the main theorem, self-contained on the basis of Mathlib. |
| [Showcase_WithProofs.lean](Showcase_WithProofs.lean) | The same statement with its proof. |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF): the theorem, the plan of the proof, the statements that Lean takes from the certificates, and the arguments that lead from them to the theorem, with the names of their Lean theorems. |
| [LeanCode](LeanCode) | The Lean code of the verification: checkers and their soundness theorems (`CAP`), the reader of hexadecimal numerals (`CAPNumeral`), and the proof for 28 points (`T28`): 562 modules with definitions, soundness theorems, analytic arguments and small certificates. |
| [Certificates](Certificates) | The data of the certificates: 5,294 further modules of the library `T28`, stored in 21 compressed archives (161 MB), the list of the SHA-256 of all modules, and the program that unpacks them into `LeanCode/T28`. |
| [Visualization](Visualization) | The animation above, an SVG file of 167 kB, and the program that writes it. |
| [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json), [lean-toolchain](lean-toolchain) | The Lake project. They pin Lean 4.33.0 and the revision of Mathlib. |

## Building

The project uses Lean 4.33.0. The dependencies are pinned in
[lake-manifest.json](lake-manifest.json). To unpack the certificates and to compile both showcase
files with everything that they import, run

```sh
python3 Certificates/unpack.py
lake exe cache get
LEAN_NUM_THREADS=4 lake build
```

`Showcase.lean` produces one expected `sorry` warning. `Certificates/unpack.py` writes the 5,294
data modules into `LeanCode/T28` and compares all 5,856 modules of the three libraries with the
SHA-256 values of [Certificates/MANIFEST.sha256](Certificates/MANIFEST.sha256); it needs Python 3
only. The unpacked modules need 345 MB of disk space and the `.lake` directory, without Mathlib, 6.3
GB.

`lake build` compiles 5,856 modules of this repository and the two showcase files on top of Mathlib,
in about 28.5 hours of CPU time. `LEAN_NUM_THREADS` is the number of modules that are compiled at a
time. On 18 machines with several modules at a time on each, the libraries were compiled in about 17
minutes. The largest module, `T28.GenRestA`, needs 7.3 GB of memory, and the last one,
`Showcase_WithProofs`, needs 8.6 GB. So one module at a time needs a machine with 16 GB of memory,
and four at a time need 32 GB. A process also keeps thousands of files of Mathlib open, so that the
limit of the system for open files can bound the number of modules that can be compiled at a time.

## The reference proof

An earlier computer-assisted proof of the theorem, with programs in Python and C++ that verify its
own certificates, preceded the formalization. The Lean proof follows its geometric arguments and
does not use any of its programs or results; the certificates for the distances, for the
triangulations and for the comparison near $X$ are different.
