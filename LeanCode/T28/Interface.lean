import T28.Harmonic
import T28.HullEulerPhysical
import T28.HullPhysicalAngles
import T28.HullLowerDegree

/-! # Statements that connect the parts of the proof

Every `Sxx` is the Lean form of the analytic lemma `Axx` of the blueprint, as a proposition about
minimizers. A part of the proof may assume earlier statements as hypotheses and must prove its own;
`T28/Main.lean` combines them. Certificate lemmas do not appear here. -/

namespace T28
open Finset CaseGeometry
open scoped RealInnerProductSpace
noncomputable section

/-- The energy threshold of the proof. -/
def U : ℝ := 310.491543
def chord (Y : Config) (i j : Label) : ℝ := ‖Y i - Y j‖
/-- Contacts, D04. -/
def Contact (Y : Config) (i j : Label) : Prop := i ≠ j ∧ chord Y i j ≤ 0.9
/-- Every closed cap of height `h` contains a point: the hull contains the ball of radius `h`. -/
def Cap (Y : Config) (h : ℝ) : Prop := ∀ n : V, ‖n‖ = 1 → ∃ i, h < ⟪n, Y i⟫

open Classical in
def contacts (Y : Config) : Finset (Label × Label) := univ.filter fun p => p.1 < p.2 ∧ Contact Y p.1 p.2
open Classical in
def contactDeg (Y : Config) (i : Label) : ℕ := (univ.filter fun j => Contact Y i j).card
open Classical in
def common (Y : Config) (i j : Label) : Finset Label := univ.filter fun k => Contact Y i k ∧ Contact Y j k

namespace CaseGeometry.Faceted
variable {Y : Config} (A : Faceted Y)
/-- Edges, long edges and degrees of the hull triangulation. -/
def Edge (i j : Label) : Prop := adjacent A.mask i j = true
def Long (i j : Label) : Prop := A.Edge i j ∧ 0.9 < chord Y i j
def deg (i : Label) : ℕ := (A.neighbors i).card
open Classical in
def longSet : Finset (Label × Label) := univ.filter fun p => p.1 < p.2 ∧ A.Long p.1 p.2
/-- The number `q` of long edges. -/
def q : ℕ := A.longSet.card
/-- The number `n_d` of vertices of degree `d`. -/
def num (d : ℕ) : ℕ := (univ.filter fun i => A.deg i = d).card
open Classical in
/-- `y` of D06: the long edges at `i`. -/
def spokes (i : Label) : ℕ := (univ.filter fun j => A.Long i j).card
end CaseGeometry.Faceted

/-- The critical points of the reference family in a small box. -/
def Critical (a b c d : ℝ) : Prop :=
  a ∈ Set.Icc (-727 / 1000 : ℝ) (-726 / 1000) ∧ b ∈ Set.Icc (262 / 1000 : ℝ) (263 / 1000) ∧
    c ∈ Set.Icc (334 / 1000 : ℝ) (335 / 1000) ∧ d ∈ Set.Icc (116 / 1000 : ℝ) (117 / 1000) ∧
    HasDerivAt (fun t => F t b c d) 0 a ∧ HasDerivAt (fun t => F a t c d) 0 b ∧
    HasDerivAt (fun t => F a b t d) 0 c ∧ HasDerivAt (fun t => F a b c t) 0 d
/-- Lower ends of intervals of length `10^(-100)`. -/
def a0 : ℝ := -7265661924618311019987787261042619618253345776190977135853464721962132188726610631638789965855434248 / 10 ^ 100
def b0 : ℝ := 2625426397693143778141211332898929780609033463463369265608561438095793487385033547846278432398773434 / 10 ^ 100
def c0 : ℝ := 3349469694286205593746821692366242248049210651372777625439006790949719717165754482735238172525121482 / 10 ^ 100
def d0 : ℝ := 1167176329788585512389206135740753296269016944837929436024111204678033468213716357635837514943683225 / 10 ^ 100
def e0 : ℝ := 3104915423582018490412778350807168821101621712695741929934570716111897230427383299656746852951042844697 / 10 ^ 100
/-- The maps of the symmetry group: rotations by the cyclic permutations of the axes and the changes of two signs. -/
def Symm12 (R : V ≃ₗᵢ[ℝ] V) : Prop :=
  ∃ (k : Fin 3) (s t : ℝ), (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧ ∀ v : V,
    R v = !₂[s * v (0 - k), t * v (1 - k), s * t * v (2 - k)]

/-- A06 with the digits of T01. -/
def S06 : Prop := ∃ a b c d : ℝ, Critical a b c d ∧
  (∀ a' b' c' d' : ℝ, Critical a' b' c' d' → a' = a ∧ b' = b ∧ c' = c ∧ d' = d) ∧
  a0 < a ∧ a < a0 + 1 / 10 ^ 100 ∧ b0 < b ∧ b < b0 + 1 / 10 ^ 100 ∧
  c0 < c ∧ c < c0 + 1 / 10 ^ 100 ∧ d0 < d ∧ d < d0 + 1 / 10 ^ 100 ∧
  e0 < F a b c d ∧ F a b c d < e0 + 1 / 10 ^ 100 ∧ admissible (conf a b c d) ∧
  ∀ R : V ≃ₗᵢ[ℝ] V, Set.range (R ∘ conf a b c d) = Set.range (conf a b c d) ↔ Symm12 R

/-- A07. -/
def S07 : Prop := ∀ Y, minimizes Y → energy Y < U ∧ ∀ i j, i ≠ j → 0.562 < chord Y i j
/-- A09. -/
def S09 : Prop := ∀ Y, minimizes Y → ∀ i j, 0.876 ≤ chord Y i j → chord Y i j ≤ 1.120 → (common Y i j).Nonempty
/-- A10. The bound for the edges follows with `edge_product_of_support`. -/
def S10 : Prop := ∀ Y, admissible Y → energy Y ≤ U → Cap Y 0.826
/-- A11. -/
def S11 : Prop := ∀ Y, minimizes Y → ∀ (A : Faceted Y) i j, Contact Y i j → A.Edge i j
/-- A12. -/
def S12 : Prop := ∀ Y, minimizes Y → ∀ (i : Label) (e : V), ⟪e, Y i⟫ = 0 → e ≠ 0 → ∃ j, Contact Y i j ∧ 0 < ⟪e, Y j⟫
/-- A14. It follows from A15 with `lower_degree`. -/
def S14 : Prop := ∀ Y, minimizes Y → ∀ (A : Faceted Y) i, 4 ≤ A.deg i
/-- A15. -/
def S15 : Prop := ∀ Y, minimizes Y → ∀ A : Faceted Y, faces A.mask ⊆ A.tiles
/-- A16. -/
def S16 : Prop := ∀ Y, minimizes Y → ∀ (n : V) (d : ℝ), ‖n‖ = 1 → (∀ l, ⟪n, Y l⟫ ≤ d) → ∀ i j k,
  i ≠ j → j ≠ k → k ≠ i → ⟪n, Y i⟫ = d → ⟪n, Y j⟫ = d → ⟪n, Y k⟫ = d →
  chord Y i j < 0.9 ∨ chord Y j k < 0.9 ∨ chord Y k i < 0.9
/-- A17: the common contact of a long edge is the apex of one of its two faces. -/
def S17 : Prop := ∀ Y, minimizes Y → ∀ (A : Faceted Y) i j, A.Long i j →
  ∃ k, {i, j, k} ∈ A.tiles ∧ Contact Y i k ∧ Contact Y j k
/-- The determinant of three points. -/
def side (Y : Config) (i j k : Label) : ℝ := Matrix.det !![Y i 0, Y i 1, Y i 2; Y j 0, Y j 1, Y j 2; Y k 0, Y k 1, Y k 2]
/-- A19, reduced: every hull edge has chord below `1.0915`. -/
def S19 : Prop := ∀ Y, minimizes Y → Cap Y 0.838
/-- A23, first form, in the notation of a pair of faces. -/
def corner (Y : Config) (i j k : Label) : ℝ :=
  (chord Y i k ^ 2 + chord Y j k ^ 2 - chord Y i j ^ 2) / (chord Y i k * chord Y j k)
def S23 : Prop := ∀ Y, minimizes Y → ∀ (A : Faceted Y) i j k l, k ≠ l → {i, j, k} ∈ A.tiles → {i, j, l} ∈ A.tiles →
  0 ≤ corner Y i j k + corner Y i j l ∧
  (chord Y i j ^ 2 - chord Y i k ^ 2 - chord Y j k ^ 2) / |side Y i j k| +
    (chord Y i j ^ 2 - chord Y i l ^ 2 - chord Y j l ^ 2) / |side Y i j l| ≤ 0
/-- A24(a). -/
def S24a : Prop := ∀ Y, minimizes Y → ∀ (A : Faceted Y) i j k l, k ≠ l → {i, j, k} ∈ A.tiles → {i, j, l} ∈ A.tiles →
  ¬ A.Edge k l ∧ chord Y i j ^ 2 + chord Y k l ^ 2 ≤
    chord Y i k ^ 2 + chord Y j k ^ 2 + chord Y i l ^ 2 + chord Y j l ^ 2
/-- An edge whose charge can be positive: a long edge, or one with a short quadrilateral. -/
def Charged (Y : Config) (i j k l : Label) : Prop :=
  0.9 < chord Y i j ∨ chord Y i k ^ 2 + chord Y j k ^ 2 + chord Y i l ^ 2 + chord Y j l ^ 2 < 1.085 + chord Y i j ^ 2
/-- Two charged edges with the same opposite pair agree. It replaces the count of common contacts. -/
def S24c : Prop := ∀ Y, minimizes Y → ∀ (A : Faceted Y) i j i' j' k l, k ≠ l → {i, j, k} ∈ A.tiles → {i, j, l} ∈ A.tiles →
  {i', j', k} ∈ A.tiles → {i', j', l} ∈ A.tiles → Charged Y i j k l → Charged Y i' j' k l →
  ({i, j} : Finset Label) = {i', j'}

end
end T28
