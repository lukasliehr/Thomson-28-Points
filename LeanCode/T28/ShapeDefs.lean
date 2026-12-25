import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.VecNotation

/-!
# The definitions of the symmetry group and of the polyhedron

The definitions of `Showcase.lean` that describe the shape of the configuration `X(a, b, c, d)`,
word for word: its points, the twelve rotations of the tetrahedron, and the lists of the 78 edges
and of the 52 triangles.
-/

noncomputable section

namespace T28.Shape

open Real

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-! ## A tetrahedron and two orbits of twelve points -/

/-- The point of the unit sphere in the direction of the vector `(x, y, z)`: the vector divided by
its length `√(x² + y² + z²)`. Here `!₂[x, y, z]` is the Euclidean vector with coordinates
`(x, y, z)`. -/
def direction (x y z : ℝ) : Point :=
  (1 / √(x ^ 2 + y ^ 2 + z ^ 2)) • !₂[x, y, z]

/-- `X(a, b, c, d)` consists of the points in the directions `(1, 1, 1)`, `(a, b, 1)` and
`(c, 1, d)` and of all points that arise from these three by cyclic permutations of the coordinates
and by changes of the signs of two coordinates. The first direction gives the four vertices of a
regular tetrahedron, the labels `0, …, 3`; the second gives the twelve points with the labels
`4, …, 15`, and the third the twelve points with the labels `16, …, 27`. Here `![x₀, …, x₂₇]` is the
family with the entries `x₀, …, x₂₇`. -/
def X (a b c d : ℝ) : Fin 28 → Point :=
  ![direction 1 1 1, direction 1 (-1) (-1), direction (-1) 1 (-1), direction (-1) (-1) 1,
    direction a b 1, direction a (-b) (-1), direction (-a) b (-1), direction (-a) (-b) 1,
    direction 1 a b, direction 1 (-a) (-b), direction (-1) a (-b), direction (-1) (-a) b,
    direction b 1 a, direction b (-1) (-a), direction (-b) 1 (-a), direction (-b) (-1) a,
    direction c 1 d, direction c (-1) (-d), direction (-c) 1 (-d), direction (-c) (-1) d,
    direction d c 1, direction d (-c) (-1), direction (-d) c (-1), direction (-d) (-c) 1,
    direction 1 d c, direction 1 (-d) (-c), direction (-1) d (-c), direction (-1) (-d) c]

/-! ## The symmetry group -/

/-- The two signs. -/
def signs : Fin 2 → ℝ :=
  ![1, -1]

/-- The twelve rotations of the regular tetrahedron with the vertices `(1, 1, 1)`, `(1, -1, -1)`,
`(-1, 1, -1)` and `(-1, -1, 1)`: the map `symmetry k s t` moves every coordinate of a point by `k`
places in cyclic order and then multiplies the first coordinate by `signs s`, the second by
`signs t` and the third by the product of these two signs. For `k = 0` these are the identity and
the rotations by `π` about the three coordinate axes, and for `k = 1` and `k = 2` they are the eight
rotations by `±2π/3` about the four axes through a vertex and the centre of the tetrahedron. The
index `j - k` of a coordinate is read modulo `3`. -/
def symmetry (k : Fin 3) (s t : Fin 2) (p : Point) : Point :=
  !₂[signs s * p (0 - k), signs t * p (1 - k), signs s * signs t * p (2 - k)]

/-- The map `f` of `ℝ³` is a symmetry of the configuration `Z`: it maps the set of the points of
`Z` onto itself. Here `Set.range Z` is the set `{Z 0, …, Z 27}` of the points of `Z`, and
`f '' S` is the image of the set `S` under `f`. -/
def IsSymmetry (f : Point → Point) (Z : Fin 28 → Point) : Prop :=
  f '' Set.range Z = Set.range Z

/-- The symmetry group of `Z` is the rotation group `T` of a regular tetrahedron: the twelve maps
`symmetry k s t` are symmetries of `Z`, and every orthogonal transformation that is a symmetry of
`Z` is one of them. In particular, no reflection is a symmetry of `Z`. Here `⇑U` is the orthogonal
transformation `U` as a map of `ℝ³`. -/
def HasSymmetryGroupT (Z : Fin 28 → Point) : Prop :=
  (∀ k s t, IsSymmetry (symmetry k s t) Z) ∧
    ∀ U : Point ≃ₗᵢ[ℝ] Point, IsSymmetry U Z → ∃ k s t, ⇑U = symmetry k s t

/-! ## The polyhedron -/

/-- The 78 edges of the polyhedron, as pairs of labels. -/
def edges : List (Fin 28 × Fin 28) :=
  [(0, 7), (0, 9), (0, 14), (0, 16), (0, 20), (0, 24), (1, 6), (1, 8), (1, 15), (1, 17), (1, 21),
   (1, 25), (2, 5), (2, 11), (2, 12), (2, 18), (2, 22), (2, 26), (3, 4), (3, 10), (3, 13),
   (3, 19), (3, 23), (3, 27), (4, 11), (4, 14), (4, 20), (4, 23), (4, 27), (5, 10), (5, 15),
   (5, 21), (5, 22), (5, 26), (6, 9), (6, 12), (6, 21), (6, 22), (6, 25), (7, 8), (7, 13),
   (7, 20), (7, 23), (7, 24), (8, 13), (8, 17), (8, 24), (8, 25), (9, 12), (9, 16), (9, 24),
   (9, 25), (10, 15), (10, 19), (10, 26), (10, 27), (11, 14), (11, 18), (11, 26), (11, 27),
   (12, 16), (12, 18), (12, 22), (13, 17), (13, 19), (13, 23), (14, 16), (14, 18), (14, 20),
   (15, 17), (15, 19), (15, 21), (16, 18), (17, 19), (20, 23), (21, 22), (24, 25), (26, 27)]

/-- The 52 triangular faces of the polyhedron, as triples of labels. -/
def triangles : List (Fin 28 × Fin 28 × Fin 28) :=
  [(0, 7, 20), (0, 7, 24), (0, 9, 16), (0, 9, 24), (0, 14, 16), (0, 14, 20), (1, 6, 21),
   (1, 6, 25), (1, 8, 17), (1, 8, 25), (1, 15, 17), (1, 15, 21), (2, 5, 22), (2, 5, 26),
   (2, 11, 18), (2, 11, 26), (2, 12, 18), (2, 12, 22), (3, 4, 23), (3, 4, 27), (3, 10, 19),
   (3, 10, 27), (3, 13, 19), (3, 13, 23), (4, 11, 14), (4, 11, 27), (4, 14, 20), (4, 20, 23),
   (5, 10, 15), (5, 10, 26), (5, 15, 21), (5, 21, 22), (6, 9, 12), (6, 9, 25), (6, 12, 22),
   (6, 21, 22), (7, 8, 13), (7, 8, 24), (7, 13, 23), (7, 20, 23), (8, 13, 17), (8, 24, 25),
   (9, 12, 16), (9, 24, 25), (10, 15, 19), (10, 26, 27), (11, 14, 18), (11, 26, 27), (12, 16, 18),
   (13, 17, 19), (14, 16, 18), (15, 17, 19)]

/-- The points of `Z` with a label in `S` form a face of the convex hull of `Z`: there is a plane
`⟨u, p⟩ = c` with all points of `Z` on one side, `⟨u, Z i⟩ ≤ c`, that contains the points with a
label in `S` and no other point of `Z`, and `S` is not empty. Here `inner ℝ u p` is the inner
product `⟨u, p⟩` of `ℝ³`. -/
def IsFace (Z : Fin 28 → Point) (S : Set (Fin 28)) : Prop :=
  S.Nonempty ∧ ∃ (u : Point) (c : ℝ), u ≠ 0 ∧
    ∀ i, inner ℝ u (Z i) ≤ c ∧ (inner ℝ u (Z i) = c ↔ i ∈ S)

/-- The convex hull of `Z` is a polyhedron with the 28 vertices `Z 0, …, Z 27`, the 78 edges of the
list `edges` and the 52 triangular faces of the list `triangles`: the faces of `Z` are its single
points, the pairs of `edges` and the triples of `triangles`, and no other sets. -/
def IsPolyhedron (Z : Fin 28 → Point) : Prop :=
  ∀ S : Set (Fin 28), IsFace Z S ↔
    (∃ i, S = {i}) ∨ (∃ i j, (i, j) ∈ edges ∧ S = {i, j}) ∨
      (∃ i j k, (i, j, k) ∈ triangles ∧ S = {i, j, k})

end T28.Shape
