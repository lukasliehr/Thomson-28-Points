import Mathlib
import T28.End
import T28.ShapePolyhedron

/-!
# The Thomson problem for 28 points

The Thomson problem asks for the configurations of `N` points on the unit sphere of `ℝ³` that
minimize the Coulomb energy, the sum of the reciprocal distances over all pairs of points.
This file states its solution for `N = 28`: the minimizer consists of the four vertices of a regular
tetrahedron and of two sets of twelve points, each of which is an orbit of the rotation group `T` of
this tetrahedron; it is unique up to orthogonal transformations and relabelling of the points, its
symmetry group is the group `T`, which has twelve elements, and its convex hull is a polyhedron with
78 edges and 52 triangular faces.

All definitions needed to read the statement are included here.
This companion supplies the complete proof of the statement in `Showcase.lean`.
-/

noncomputable section

namespace Thomson28

open Real

/-! ## Configurations and Coulomb energy -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Twenty-eight distinct points on the unit sphere. -/
def IsConfiguration (Y : Fin 28 → Point) : Prop :=
  (∀ i, ‖Y i‖ = 1) ∧ Function.Injective Y

/-- The Coulomb energy, summed over the 378 unordered pairs of points.
(For two equal points Lean evaluates `1 / 0` to `0`; the theorem below concerns configurations
of distinct points only.) -/
def E (Y : Fin 28 → Point) : ℝ :=
  ∑ i : Fin 28, ∑ j : Fin 28 with i < j, 1 / ‖Y i - Y j‖

/-- `Y` arises from `Z` by an orthogonal transformation and a permutation of the labels.
Here `Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that is, of
the orthogonal transformations, and `Equiv.Perm (Fin 28)` is the type of the permutations of the
labels `0, …, 27`. -/
def Congruent (Y Z : Fin 28 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 28)),
    ∀ i, Y i = U (Z (σ i))

/-- `Z` is a configuration that attains the global minimum of the energy, and equality occurs
exactly at its congruent copies. -/
def IsUniqueMinimizer (Z : Fin 28 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    E Z ≤ E Y ∧ (E Y = E Z ↔ Congruent Y Z)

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

/-- `(a, b, c, d)` is a critical point: it lies in the box
`[-0.727, -0.726] × [0.262, 0.263] × [0.334, 0.335] × [0.116, 0.117]`, and the four partial
derivatives of the energy `E(X(s, t, u, v))` vanish at `(s, t, u, v) = (a, b, c, d)`. -/
def IsCriticalPoint (a b c d : ℝ) : Prop :=
  (-0.727 ≤ a ∧ a ≤ -0.726) ∧ (0.262 ≤ b ∧ b ≤ 0.263) ∧
    (0.334 ≤ c ∧ c ≤ 0.335) ∧ (0.116 ≤ d ∧ d ≤ 0.117) ∧
    HasDerivAt (fun s => E (X s b c d)) 0 a ∧ HasDerivAt (fun t => E (X a t c d)) 0 b ∧
    HasDerivAt (fun u => E (X a b u d)) 0 c ∧ HasDerivAt (fun v => E (X a b c v)) 0 d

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

/-! ## The main theorem -/

/-- A decimal number with 100 decimal places, which approximates the parameter `a` of the theorem
from below. -/
def a₀ : ℝ :=
  -0.7265661924618311019987787261042619618253345776190977135853464721962132188726610631638789965855434248

/-- A decimal number with 100 decimal places, which approximates the parameter `b` from below. -/
def b₀ : ℝ :=
  0.2625426397693143778141211332898929780609033463463369265608561438095793487385033547846278432398773434

/-- A decimal number with 100 decimal places, which approximates the parameter `c` from below. -/
def c₀ : ℝ :=
  0.3349469694286205593746821692366242248049210651372777625439006790949719717165754482735238172525121482

/-- A decimal number with 100 decimal places, which approximates the parameter `d` from below. -/
def d₀ : ℝ :=
  0.1167176329788585512389206135740753296269016944837929436024111204678033468213716357635837514943683225

/-- A decimal number with 100 decimal places, which approximates the minimal energy from below. -/
def E₀ : ℝ :=
  310.4915423582018490412778350807168821101621712695741929934570716111897230427383299656746852951042844697

/-! ## The proof

The library `T28` proves the theorem for the configuration `T28.conf a b c d` with the energy
`T28.energy` (`T28.thomson28`), and its module `T28.ShapePolyhedron` proves the statement about the
polyhedron. The lemmas below translate the definitions of the library into those of this file. -/

/-- The configuration `X a b c d` is the configuration `T28.conf a b c d` of the proof. The two
definitions list the same coordinates; the lengths `√(x² + y² + z²)` differ only in the order and in
the signs of `x`, `y` and `z`. -/
theorem X_eq : X = T28.conf := by
  funext a b c d i
  fin_cases i <;> ext k <;> fin_cases k <;>
    simp [X, direction, T28.conf, -Fin.ofNat_eq_cast] <;> ring_nf

/-- The energy is the energy of the proof. -/
theorem E_eq : E = T28.energy := by
  funext Y
  simp only [E, T28.energy, Finset.sum_filter, one_div]

/-- The critical points are the critical points of the proof. -/
theorem isCriticalPoint_iff (a b c d : ℝ) :
    IsCriticalPoint a b c d ↔ T28.Critical a b c d := by
  have h₁ : (fun s => E (X s b c d)) = fun s => T28.F s b c d := by rw [X_eq, E_eq]; rfl
  have h₂ : (fun t => E (X a t c d)) = fun t => T28.F a t c d := by rw [X_eq, E_eq]; rfl
  have h₃ : (fun u => E (X a b u d)) = fun u => T28.F a b u d := by rw [X_eq, E_eq]; rfl
  have h₄ : (fun v => E (X a b c v)) = fun v => T28.F a b c v := by rw [X_eq, E_eq]; rfl
  unfold IsCriticalPoint T28.Critical
  rw [h₁, h₂, h₃, h₄, Set.mem_Icc, Set.mem_Icc, Set.mem_Icc, Set.mem_Icc]
  norm_num

/-- The relation `Congruent` is the congruence of the proof. -/
theorem congruent_iff (Y Z : Fin 28 → Point) : Congruent Y Z ↔ T28.Congruent Y Z :=
  Iff.rfl

/-- The map `symmetry k s t` is one of the twelve orthogonal transformations `T28.Ref.symMap` of the
proof. -/
theorem symmetry_eq_symMap (k : Fin 3) (s t : Fin 2) :
    symmetry k s t = ⇑(T28.Ref.symMap (k, decide (s = 1), decide (t = 1))) := by
  have h : ∀ r : Fin 2, signs r = T28.Ref.sgn (decide (r = 1)) := by
    simp [Fin.forall_fin_two, signs, T28.Ref.sgn]
  funext p
  rw [T28.Ref.symMap_apply, symmetry, T28.Ref.symFun, h s, h t]

/-- The symmetry group, from the last statement of `T28.thomson28`: the orthogonal transformations
that map the set of the points onto itself are those with the property `T28.Symm12`. -/
theorem hasSymmetryGroupT {a b c d : ℝ} (h : ∀ R : T28.V ≃ₗᵢ[ℝ] T28.V,
    Set.range (R ∘ T28.conf a b c d) = Set.range (T28.conf a b c d) ↔ T28.Symm12 R) :
    HasSymmetryGroupT (T28.conf a b c d) := by
  refine ⟨fun k s t => ?_, fun U hU => ?_⟩
  · -- each of the twelve maps is a symmetry
    rw [symmetry_eq_symMap, IsSymmetry, ← Set.range_comp, h]
    refine ⟨k, T28.Ref.sgn (decide (s = 1)), T28.Ref.sgn (decide (t = 1)), ?_, ?_, fun v => rfl⟩
    · cases decide (s = 1) <;> simp [T28.Ref.sgn]
    · cases decide (t = 1) <;> simp [T28.Ref.sgn]
  · -- each symmetry is one of the twelve maps
    rw [IsSymmetry, ← Set.range_comp, h] at hU
    obtain ⟨k, s, t, hs, ht, hv⟩ := hU
    have sign : ∀ r : ℝ, r = 1 ∨ r = -1 → ∃ i : Fin 2, signs i = r := by
      rintro r (rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
    obtain ⟨i, rfl⟩ := sign s hs
    obtain ⟨j, rfl⟩ := sign t ht
    exact ⟨k, i, j, funext hv⟩

/-- The polyhedron, from `T28.Shape.polyhedron`. The module `T28.ShapeDefs` contains the definitions
of this file word for word, so that the two statements are the same. -/
theorem isPolyhedron {a b c d : ℝ} (h : IsCriticalPoint a b c d) : IsPolyhedron (X a b c d) :=
  T28.Shape.polyhedron h.1 h.2.1 h.2.2.1 h.2.2.2.1

/-- **The Thomson problem for 28 points.** There are real numbers `a`, `b`, `c` and `d` with the
following properties.

* `a` lies strictly between `a₀` and `a₀ + 10⁻¹⁰⁰`, and in the same way `b`, `c` and `d` lie in the
  intervals of length `10⁻¹⁰⁰` that begin at `b₀`, `c₀` and `d₀`.
* `(a, b, c, d)` is the only critical point: it is the only point of the box
  `[-0.727, -0.726] × [0.262, 0.263] × [0.334, 0.335] × [0.116, 0.117]` at which the four partial
  derivatives of the energy `E(X(s, t, u, v))` vanish. This determines the four numbers.
* `X(a, b, c, d)` is a configuration of 28 distinct points on the unit sphere, every such
  configuration `Y` satisfies `E(X(a, b, c, d)) ≤ E(Y)`, and equality holds exactly when `Y` arises
  from `X(a, b, c, d)` by an orthogonal transformation and a relabelling of the points.
* The symmetry group of `X(a, b, c, d)` is the rotation group `T` of a regular tetrahedron: the
  twelve maps `symmetry k s t` map the set of the points of `X(a, b, c, d)` onto itself, and they
  are the only orthogonal transformations with this property.
* The convex hull of `X(a, b, c, d)` is a polyhedron with 28 vertices, 78 edges and 52 triangular
  faces: a plane that has all points of `X(a, b, c, d)` on one side and contains one of them
  contains exactly one of them, or the two points of one of the 78 edges, or the three points of one
  of the 52 triangles, and each of these sets occurs.
* The minimal energy `E(X(a, b, c, d))` lies strictly between `E₀` and `E₀ + 10⁻¹⁰⁰`, so that the
  digits of `E₀` are its first 100 decimal places.

Every minimizer arises from `X(a, b, c, d)` by an orthogonal transformation and a relabelling of the
points, so that its symmetry group and its convex hull arise from those of `X(a, b, c, d)` by the
same orthogonal transformation. -/
theorem thomson_28_points :
    ∃ a b c d : ℝ,
      a₀ < a ∧ a < a₀ + 1 / 10 ^ 100 ∧ b₀ < b ∧ b < b₀ + 1 / 10 ^ 100 ∧
      c₀ < c ∧ c < c₀ + 1 / 10 ^ 100 ∧ d₀ < d ∧ d < d₀ + 1 / 10 ^ 100 ∧
      (∀ s t u v, IsCriticalPoint s t u v ↔ s = a ∧ t = b ∧ u = c ∧ v = d) ∧
      IsUniqueMinimizer (X a b c d) ∧
      HasSymmetryGroupT (X a b c d) ∧
      IsPolyhedron (X a b c d) ∧
      E₀ < E (X a b c d) ∧ E (X a b c d) < E₀ + 1 / 10 ^ 100 := by
  obtain ⟨a, b, c, d, hcrit, huniq, ha, ha', hb, hb', hc, hc', hd, hd', hE, hE', hX, hmin, hsym⟩ :=
    T28.thomson28
  have ea : a₀ = T28.a0 := by norm_num [a₀, T28.a0]
  have eb : b₀ = T28.b0 := by norm_num [b₀, T28.b0]
  have ec : c₀ = T28.c0 := by norm_num [c₀, T28.c0]
  have ed : d₀ = T28.d0 := by norm_num [d₀, T28.d0]
  have eE : E₀ = T28.e0 := by norm_num [E₀, T28.e0]
  have poly : IsPolyhedron (X a b c d) := isPolyhedron ((isCriticalPoint_iff a b c d).2 hcrit)
  rw [X_eq] at poly
  rw [X_eq, E_eq, ea, eb, ec, ed, eE]
  refine ⟨a, b, c, d, ha, ha', hb, hb', hc, hc', hd, hd', fun s t u v => ?_, ?_,
    hasSymmetryGroupT hsym, poly, hE, hE'⟩
  · -- the critical point is unique
    rw [isCriticalPoint_iff]
    exact ⟨huniq s t u v, by rintro ⟨rfl, rfl, rfl, rfl⟩; exact hcrit⟩
  · -- the global minimum and its uniqueness
    refine ⟨⟨hX.2, hX.1⟩, fun Y hY => ?_⟩
    rw [E_eq, congruent_iff]
    exact hmin Y ⟨hY.2, hY.1⟩

end Thomson28

/-- info: 'Thomson28.thomson_28_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thomson28.thomson_28_points
