import T28.FanUnique

/-! Every charged edge of the hull satisfies the convexity assumption of `opposite_unique`. -/

namespace T28
open Finset CaseGeometry
open scoped RealInnerProductSpace
noncomputable section

namespace Unique
theorem conv {c u v P Q s t : ℝ} (c1 : 0 < 1 - c ^ 2) (s0 : s ≠ 0) (t0 : t ≠ 0)
    (hs : s ^ 2 = (1 - c ^ 2) * (1 - u ^ 2) - (P - c * u) ^ 2) (ht : t ^ 2 = (1 - c ^ 2) * (1 - v ^ 2) - (Q - c * v) ^ 2)
    (X : 0 < P - c * u) (h : 0 ≤ Q - c * v ∨ (1 - u ^ 2) * (Q - c * v) ^ 2 < (1 - v ^ 2) * (P - c * u) ^ 2) :
    0 < |t| * (P - c * u) + |s| * (Q - c * v) := by
  have s1 := abs_pos.mpr s0; have t1 := abs_pos.mpr t0
  rcases le_or_gt 0 (Q - c * v) with z | z
  · have := mul_pos t1 X; have := mul_nonneg s1.le z; linarith
  · have h := h.resolve_left (not_le.mpr z)
    by_contra! bad
    have a0 := mul_pos t1 X
    have le : |t| * (P - c * u) ≤ |s| * -(Q - c * v) := by linarith
    have sq := mul_self_le_mul_self a0.le le
    have e1 : |t| * (P - c * u) * (|t| * (P - c * u)) = t ^ 2 * (P - c * u) ^ 2 := by rw [← sq_abs t]; ring
    have e2 : |s| * -(Q - c * v) * (|s| * -(Q - c * v)) = s ^ 2 * (Q - c * v) ^ 2 := by rw [← sq_abs s]; ring
    rw [e1, e2, hs, ht] at sq
    have := mul_pos c1 (sub_pos.mpr h)
    linarith

/-- Three points of the sphere in a plane of the height `s ≥ 0.838`: the circumradius is small. -/
theorem low_third {a b p n : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hp : ‖p‖ = 1) (hn : ‖n‖ = 1) {s : ℝ} (hs : 0.838 < s)
    (na : ⟪n, a⟫ = s) (nb : ⟪n, b⟫ = s) (np : ⟪n, p⟫ = s) : 0.21885 + 0.12654 * ⟪a, b⟫ + 0.13357 * ⟪a, p⟫ ≤ ⟪b, p⟫ := by
  have aa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have bb : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have pp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp]; norm_num
  have h := real_inner_le_norm n ((-0.0695 : ℝ) • a + (0.5203 : ℝ) • b + (0.5492 : ℝ) • p)
  rw [hn, one_mul] at h
  simp only [inner_add_right, real_inner_smul_right, na, nb, np] at h
  have g : ‖(-0.0695 : ℝ) • a + (0.5203 : ℝ) • b + (0.5492 : ℝ) • p‖ ^ 2 = 0.0695 ^ 2 + 0.5203 ^ 2 + 0.5492 ^ 2 -
      2 * 0.0695 * 0.5203 * ⟪a, b⟫ - 2 * 0.0695 * 0.5492 * ⟪a, p⟫ + 2 * 0.5203 * 0.5492 * ⟪b, p⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, aa, bb, pp, real_inner_comm a b,
      real_inner_comm a p, real_inner_comm b p]
    ring
  have q : 0.838 ^ 2 ≤ ‖(-0.0695 : ℝ) • a + (0.5203 : ℝ) • b + (0.5492 : ℝ) • p‖ ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have l1 := (abs_le.mp (abs_real_inner_le_norm a b)).1
  have l2 := (abs_le.mp (abs_real_inner_le_norm a p)).1
  rw [ha, hb] at l1; rw [ha, hp] at l2
  rw [g] at q
  norm_num at q ⊢
  linarith

theorem long_num {c u v P Q : ℝ} (c1 : c < 0.595) (u0 : 0.595 ≤ u) (u1 : u < 0.8415155) (P0 : 0.595 ≤ P)
    (v0 : 0.404488 < v) (v1 : v < 0.8415155) (Q0 : 0.21885 + 0.12654 * c + 0.13357 * v ≤ Q) :
    0 < P - c * u ∧ (0 ≤ Q - c * v ∨ (1 - u ^ 2) * (Q - c * v) ^ 2 < (1 - v ^ 2) * (P - c * u) ^ 2) := by
  have x : 0.595 * (1 - u) ≤ P - c * u := by nlinarith only [c1, u0, P0]
  have x0 : 0 < 0.595 * (1 - u) := by linarith
  refine ⟨by linarith, ?_⟩
  rcases le_or_gt 0 (Q - c * v) with z | z
  · exact .inl z
  · right
    have z0 := mul_nonneg (sub_nonneg.mpr c1.le) (by linarith : 0 ≤ v - 0.12654)
    have z1 : -(Q - c * v) < 0.09417 := by nlinarith only [z0, v1, Q0]
    have z2 : (Q - c * v) ^ 2 ≤ 0.008868 := by nlinarith only [z, z1]
    have v2 : 0.29185 ≤ 1 - v ^ 2 := by nlinarith only [v0, v1]
    have x2 : (0.595 * (1 - u)) ^ 2 ≤ (P - c * u) ^ 2 := pow_le_pow_left₀ x0.le x 2
    have a : (1 - u ^ 2) * (Q - c * v) ^ 2 ≤ (1 - u ^ 2) * 0.008868 :=
      mul_le_mul_of_nonneg_left z2 (by nlinarith only [u0, u1])
    have b : 0.29185 * (0.595 * (1 - u)) ^ 2 ≤ (1 - v ^ 2) * (P - c * u) ^ 2 :=
      mul_le_mul v2 x2 (sq_nonneg _) (by linarith)
    refine a.trans_lt (lt_of_lt_of_le ?_ b)
    nlinarith only [u0, u1]

theorem short_num {c u v P Q : ℝ} (c0 : 0.595 ≤ c) (u0 : u < 0.8415155) (v0 : v < 0.8415155) (P0 : P < 0.8415155)
    (Q0 : Q < 0.8415155) (h : 2.4575 + c < u + P + v + Q) : 0 < P - c * u ∧ 0 ≤ Q - c * v := by
  constructor <;> nlinarith only [c0, u0, v0, P0, Q0, h]

/-- The square of the side determinant, seen from the first point. -/
theorem side_sq {a b p : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hp : ‖p‖ = 1) :
    sideMap a b p ^ 2 = (1 - ⟪a, b⟫ ^ 2) * (1 - ⟪a, p⟫ ^ 2) - (⟪b, p⟫ - ⟪a, b⟫ * ⟪a, p⟫) ^ 2 := by
  have e : sideMap a b p = PhysicalFace.oriented a b p := rfl
  rw [e, PhysicalFace.oriented_sq _ _ _ ha hb hp]; ring

theorem side_sq' {a b p : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hp : ‖p‖ = 1) :
    sideMap a b p ^ 2 = (1 - ⟪b, a⟫ ^ 2) * (1 - ⟪b, p⟫ ^ 2) - (⟪a, p⟫ - ⟪b, a⟫ * ⟪b, p⟫) ^ 2 := by
  rw [side_sq ha hb hp, real_inner_comm a b]; ring
end Unique

theorem charged_convex (hsep : ∀ Y, minimizes Y → ∀ i j, i ≠ j → 0.563 < chord Y i j) (h19 : S19) (h15 : S15) (h17 : S17) {Y : Config} (hy : minimizes Y)
    (A : Faceted Y) {i j k l : Label} (kl : k ≠ l) (t1 : {i, j, k} ∈ A.tiles) (t2 : {i, j, l} ∈ A.tiles)
    (ch : Charged Y i j k l) :
    0 < |sideMap (Y i) (Y j) (Y l)| * Unique.ang (Y i) (Y j) (Y k) + |sideMap (Y i) (Y j) (Y k)| * Unique.ang (Y i) (Y j) (Y l) ∧
    0 < |sideMap (Y i) (Y j) (Y l)| * Unique.ang (Y j) (Y i) (Y k) + |sideMap (Y i) (Y j) (Y k)| * Unique.ang (Y j) (Y i) (Y l) := by
  have cap := Fan.cap_of_S19 h19 hy
  have un := hy.1.2
  have low := hsep Y hy
  obtain ⟨ij, ik, jk⟩ := tile_ne A t1
  obtain ⟨-, il, jl⟩ := tile_ne A t2
  have T1 := A.tile_triangle ij ik jk t1
  have T2 := A.tile_triangle ij il jl t2
  have s := A.mask_sym
  have hi (a b : Label) (ab : a ≠ b) : ⟪Y a, Y b⟫ < 0.8415155 := by
    have := chord_sq un a b; have := low a b ab; nlinarith
  have lo (a b : Label) (ab : A.Edge a b) : 0.404488 < ⟪Y a, Y b⟫ := by
    have := edge_inner A hy.1 cap (h15 Y hy A) (by norm_num) (h19 Y hy) ab; norm_num at this ⊢; linarith
  have ct (a b : Label) (ab : chord Y a b ≤ 0.9) : 0.595 ≤ ⟪Y a, Y b⟫ := by
    have := chord_sq un a b; have : 0 ≤ chord Y a b := norm_nonneg _; nlinarith
  have third {a b p : Label} (t : {a, b, p} ∈ A.tiles) : 0.21885 + 0.12654 * ⟪Y a, Y b⟫ + 0.13357 * ⟪Y a, Y p⟫ ≤ ⟪Y b, Y p⟫ := by
    obtain ⟨n, s, hn, hs, on, -⟩ := A.tile_plane (h19 Y hy) t
    exact Unique.low_third (un a) (un b) (un p) hn hs (on a (by simp)) (on b (by simp)) (on p (by simp))
  have swap {a b p : Label} (t : {a, b, p} ∈ A.tiles) : {b, a, p} ∈ A.tiles := by
    rwa [show ({b, a, p} : Finset Label) = {a, b, p} by ext; simp; tauto]
  have eij : A.Edge i j := T1.2.2.2.1
  have ejk : A.Edge j k := T1.2.2.2.2.1
  have eik : A.Edge i k := (s i k).trans T1.2.2.2.2.2
  have ejl : A.Edge j l := T2.2.2.2.2.1
  have eil : A.Edge i l := (s i l).trans T2.2.2.2.2.2
  have c1 : 0 < 1 - ⟪Y i, Y j⟫ ^ 2 := by have := hi i j ij; have := lo i j eij; nlinarith
  have c2 : 0 < 1 - ⟪Y j, Y i⟫ ^ 2 := by rwa [real_inner_comm]
  have n0 : (0 : ℝ) ≤ 0.829 := by norm_num
  have sk := A.side_nonzero hy.1 n0 cap t1 ij ik jk
  have sl := A.side_nonzero hy.1 n0 cap t2 ij il jl
  have qk := Unique.side_sq (un i) (un j) (un k)
  have ql := Unique.side_sq (un i) (un j) (un l)
  have rk := Unique.side_sq' (un i) (un j) (un k)
  have rl := Unique.side_sq' (un i) (un j) (un l)
  have cc : ⟪Y j, Y i⟫ = ⟪Y i, Y j⟫ := real_inner_comm _ _
  by_cases long : 0.9 < chord Y i j
  · have c3 : ⟪Y i, Y j⟫ < 0.595 := by have := chord_sq un i j; nlinarith
    obtain ⟨m, tm, im, jm⟩ := h17 Y hy A i j ⟨eij, long⟩
    have Tm := A.tile_triangle ij im.1 jm.1 tm
    have h2 := A.two_incident hy.1 n0 cap (h15 Y hy A) i j eij
    have sub : ({k, l} : Finset Label) ⊆ univ.filter fun z => triangle A.mask i j z := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [T1, T2]
    have eq := eq_of_subset_of_card_le sub (by rw [h2, card_pair kl])
    have mm : m ∈ ({k, l} : Finset Label) := eq ▸ mem_filter.mpr ⟨mem_univ _, Tm⟩
    simp only [mem_insert, mem_singleton] at mm
    rcases mm with rfl | rfl
    · obtain ⟨x, z⟩ := Unique.long_num c3 (ct i m im.2) (hi i m ik) (ct j m jm.2) (lo i l eil) (hi i l il) (third t2)
      obtain ⟨x', z'⟩ := Unique.long_num (cc ▸ c3) (ct j m jm.2) (hi j m jk) (ct i m im.2) (lo j l ejl) (hi j l jl) (third (swap t2))
      exact ⟨Unique.conv c1 sk sl qk ql x z, Unique.conv c2 sk sl rk rl x' z'⟩
    · obtain ⟨x, z⟩ := Unique.long_num c3 (ct i m im.2) (hi i m il) (ct j m jm.2) (lo i k eik) (hi i k ik) (third t1)
      obtain ⟨x', z'⟩ := Unique.long_num (cc ▸ c3) (ct j m jm.2) (hi j m jl) (ct i m im.2) (lo j k ejk) (hi j k jk) (third (swap t1))
      have a := Unique.conv c1 sl sk ql qk x z
      have b := Unique.conv c2 sl sk rl rk x' z'
      unfold Unique.ang
      exact ⟨by linarith only [a], by linarith only [b]⟩
  · have ch := ch.resolve_left long
    rw [chord_sq un, chord_sq un, chord_sq un, chord_sq un, chord_sq un] at ch
    have c3 := ct i j (not_lt.mp long)
    obtain ⟨x, z⟩ := Unique.short_num c3 (hi i k ik) (hi i l il) (hi j k jk) (hi j l jl) (by linarith)
    obtain ⟨x', z'⟩ := Unique.short_num (cc ▸ c3) (hi j k jk) (hi j l jl) (hi i k ik) (hi i l il) (by rw [cc]; linarith)
    exact ⟨Unique.conv c1 sk sl qk ql x (.inl z), Unique.conv c2 sk sl rk rl x' (.inl z')⟩

theorem S24c_of (hsep : ∀ Y, minimizes Y → ∀ i j, i ≠ j → 0.563 < chord Y i j) (h19 : S19) (h15 : S15) (h17 : S17) : S24c := by
  intro Y hy A i j i' j' k l kl t1 t2 t3 t4 c c'
  obtain ⟨h1, h2⟩ := charged_convex hsep h19 h15 h17 hy A kl t1 t2 c
  obtain ⟨h3, h4⟩ := charged_convex hsep h19 h15 h17 hy A kl t3 t4 c'
  exact opposite_unique A hy.1 (Fan.cap_of_S19 h19 hy) kl t1 t2 t3 t4 h1 h2 h3 h4

end
end T28
