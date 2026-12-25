import T28.TwoLensCheck
import T28.TwoExpose

/-! Two unmarked points on the same side of a marked pair, see `TwoLensCheck.lean`. -/
noncomputable section
namespace T28.Two
open Finset T28.CaseGeometry Zonal
open scoped RealInnerProductSpace

def Lq (q u v : ℝ) : ℝ := 1 - (u + v) ^ 2 / (4 - q) - (u - v) ^ 2 / q
/-- The product of the two points on the same side with the products `u, v` and `u', v'` with the marked points. -/
def Ph (q u v u' v' : ℝ) : ℝ := (u + v) * (u' + v') / (4 - q) + (u - v) * (u' - v') / q + √(Lq q u v) * √(Lq q u' v')

theorem Lq_swap (q u v : ℝ) : Lq q v u = Lq q u v := by simp only [Lq]; ring
theorem Ph_swap (q u v u' v' : ℝ) : Ph q v u v' u' = Ph q u v u' v' := by
  simp only [Ph, Lq_swap q u v, Lq_swap q u' v']; ring
theorem Ph_symm (q u v u' v' : ℝ) : Ph q u' v' u v = Ph q u v u' v' := by simp only [Ph]; ring

theorem step_u {q a b u v u' v' m : ℝ} (q0 : 0 < q) (q4 : q < 4) (h1 : a ≤ u) (h2 : u ≤ b)
    (La : 0 ≤ Lq q a v) (Lb : 0 ≤ Lq q b v) (ma : m ≤ Ph q a v u' v') (mb : m ≤ Ph q b v u' v') :
    0 ≤ Lq q u v ∧ m ≤ Ph q u v u' v' := by
  rcases eq_or_lt_of_le (h1.trans h2) with ab | ab
  · obtain rfl : u = a := by linarith
    exact ⟨La, ma⟩
  obtain ⟨l, l0, l1, rfl⟩ : ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ u = (1 - l) * a + l * b := by
    refine ⟨(u - a) / (b - a), div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith), ?_⟩
    have : b - a ≠ 0 := by linarith
    field_simp; ring
  have l1' : 0 ≤ 1 - l := by linarith
  have q4' : 0 < 4 - q := by linarith
  have e : Lq q ((1 - l) * a + l * b) v = (1 - l) * Lq q a v + l * Lq q b v + l * (1 - l) * (b - a) ^ 2 * (1 / (4 - q) + 1 / q) := by
    simp only [Lq]; field_simp; ring
  have sa := Real.sq_sqrt La
  have sb := Real.sq_sqrt Lb
  have low : ((1 - l) * √(Lq q a v) + l * √(Lq q b v)) ^ 2 ≤ Lq q ((1 - l) * a + l * b) v := by
    have p : 0 ≤ l * (1 - l) * (b - a) ^ 2 * (1 / (4 - q) + 1 / q) := by positivity
    have r : ((1 - l) * √(Lq q a v) + l * √(Lq q b v)) ^ 2 =
        (1 - l) * √(Lq q a v) ^ 2 + l * √(Lq q b v) ^ 2 - l * (1 - l) * (√(Lq q a v) - √(Lq q b v)) ^ 2 := by ring
    have s : 0 ≤ l * (1 - l) * (√(Lq q a v) - √(Lq q b v)) ^ 2 := by positivity
    rw [e, r, sa, sb]; linarith
  refine ⟨(sq_nonneg _).trans low, ?_⟩
  have k := mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le low) (Real.sqrt_nonneg (Lq q u' v'))
  have c := add_le_add (mul_le_mul_of_nonneg_left ma l1') (mul_le_mul_of_nonneg_left mb l0)
  have f : (1 - l) * Ph q a v u' v' + l * Ph q b v u' v' =
      ((1 - l) * a + l * b + v) * (u' + v') / (4 - q) + ((1 - l) * a + l * b - v) * (u' - v') / q +
      ((1 - l) * √(Lq q a v) + l * √(Lq q b v)) * √(Lq q u' v') := by
    simp only [Ph]; ring
  rw [f] at c
  have g : (1 - l) * m + l * m = m := by ring
  rw [g] at c
  rw [Ph]
  linarith

theorem step_v {q a b u v u' v' m : ℝ} (q0 : 0 < q) (q4 : q < 4) (h1 : a ≤ v) (h2 : v ≤ b)
    (La : 0 ≤ Lq q u a) (Lb : 0 ≤ Lq q u b) (ma : m ≤ Ph q u a u' v') (mb : m ≤ Ph q u b u' v') :
    0 ≤ Lq q u v ∧ m ≤ Ph q u v u' v' := by
  rw [← Lq_swap] at La Lb ⊢
  rw [← Ph_swap] at ma mb ⊢
  exact step_u q0 q4 h1 h2 La Lb ma mb

/-- A pair of corners. -/
def LensPair (q m u v u' v' : ℝ) : Prop := 0 ≤ Lq q u v ∧ 0 ≤ Lq q u' v' ∧ m ≤ Ph q u v u' v'

theorem good_right {q m u v a b c d u' v' : ℝ} (q0 : 0 < q) (q4 : q < 4) (h1 : a ≤ u') (h2 : u' ≤ b) (h3 : c ≤ v') (h4 : v' ≤ d)
    (g1 : LensPair q m u v a c) (g2 : LensPair q m u v a d) (g3 : LensPair q m u v b c) (g4 : LensPair q m u v b d) : LensPair q m u v u' v' := by
  obtain ⟨L, l1, m1⟩ := g1
  obtain ⟨-, l2, m2⟩ := g2
  obtain ⟨-, l3, m3⟩ := g3
  obtain ⟨-, l4, m4⟩ := g4
  rw [← Ph_symm] at m1 m2 m3 m4
  have x := step_v q0 q4 h3 h4 l1 l2 m1 m2
  have y := step_v q0 q4 h3 h4 l3 l4 m3 m4
  have z := step_u q0 q4 h1 h2 x.1 y.1 x.2 y.2
  exact ⟨L, z.1, by rw [← Ph_symm]; exact z.2⟩

theorem LensPair.symm {q m u v u' v' : ℝ} (h : LensPair q m u v u' v') : LensPair q m u' v' u v := ⟨h.2.1, h.1, by rw [Ph_symm]; exact h.2.2⟩

theorem corner_sound {X H a : ℤ} {cuts : List ℤ} {u v u' v' : ℤ} (hX : X = 2 * H) (h : cornerOK X H a cuts u v u' v' = true)
    {q : ℝ} (h1 : (a : ℝ) ≤ 1000000 * q) (h2 : 1000000 * q ≤ last a cuts) (q0 : 0 < q) (q4 : q < 4) :
    LensPair q (1684156 / 2000000) (u / 2000000) (v / 2000000) (u' / 2000000) (v' / 2000000) := by
  simp only [cornerOK, Bool.and_eq_true] at h
  obtain ⟨p1, p2, p3⟩ := h
  have A := Rel.of X (ellP (u + v) (u - v))
  have B := Rel.of X (ellP (u' + v') (u' - v'))
  have M := Rel.of X (muP (u + v) (u - v) (u' + v') (u' - v'))
  have r1 := A.posOn hX (by norm_num) p1 (x := q) (by push_cast; linarith) (by push_cast; linarith)
  have r2 := B.posOn hX (by norm_num) p2 (x := q) (by push_cast; linarith) (by push_cast; linarith)
  have r3 := ((A.mul B).add (Rel.smul (-1) (M.mul M))).posOn hX (by norm_num) p3 (x := q) (by push_cast; linarith) (by push_cast; linarith)
  have q4' : 0 < 4 - q := by linarith
  have D : 0 < 4000000000000 * (q * (4 - q)) := by positivity
  have ea : ∀ a b : ℤ, ev (ellP (a + b) (a - b)) q = 4000000000000 * (q * (4 - q)) * Lq q (a / 2000000) (b / 2000000) := by
    intro a b
    simp only [ellP, ev_cons, ev_nil, Lq]; push_cast; field_simp; ring
  set m : ℝ := 1684156 / 2000000 - ((u / 2000000 + v / 2000000) * (u' / 2000000 + v' / 2000000) / (4 - q) +
    (u / 2000000 - v / 2000000) * (u' / 2000000 - v' / 2000000) / q) with hm
  have em : ev (muP (u + v) (u - v) (u' + v') (u' - v')) q = 4000000000000 * (q * (4 - q)) * m := by
    simp only [muP, ev_cons, ev_nil, hm]; push_cast; field_simp; ring
  rw [ea] at r1 r2
  rw [ea, ea, em] at r3
  have l1 := pos_of_mul_pos_right r1 D.le
  have l2 := pos_of_mul_pos_right r2 D.le
  refine ⟨l1.le, l2.le, ?_⟩
  set L1 := Lq q (u / 2000000) (v / 2000000)
  set L2 := Lq q (u' / 2000000) (v' / 2000000)
  have r3' : 0 < (4000000000000 * (q * (4 - q))) ^ 2 * (L1 * L2 - m ^ 2) := by push_cast at r3; linarith
  have k : m ^ 2 ≤ L1 * L2 := by linarith [pos_of_mul_pos_right r3' (by positivity)]
  have s : m ≤ √L1 * √L2 := by
    rw [← Real.sqrt_mul l1.le]; exact Real.le_sqrt_of_sq_le k
  rw [Ph]
  linarith

theorem cornersR_sound {X H a : ℤ} {cuts : List ℤ} {u v r0 r1 s0 s1 : ℤ} (hX : X = 2 * H) (h : cornersR X H a cuts u v r0 r1 s0 s1 = true)
    {q : ℝ} (h1 : (a : ℝ) ≤ 1000000 * q) (h2 : 1000000 * q ≤ last a cuts) (q0 : 0 < q) (q4 : q < 4) {u' v' : ℝ}
    (a1 : (r0 : ℝ) / 2000000 ≤ u') (a2 : u' ≤ r1 / 2000000) (a3 : (s0 : ℝ) / 2000000 ≤ v') (a4 : v' ≤ s1 / 2000000) :
    LensPair q (1684156 / 2000000) (u / 2000000) (v / 2000000) u' v' := by
  simp only [cornersR, Bool.and_eq_true] at h
  obtain ⟨p1, p2, p3, p4⟩ := h
  exact good_right q0 q4 a1 a2 a3 a4 (corner_sound hX p1 h1 h2 q0 q4) (corner_sound hX p2 h1 h2 q0 q4)
    (corner_sound hX p3 h1 h2 q0 q4) (corner_sound hX p4 h1 h2 q0 q4)

theorem cornersU_sound {X H a : ℤ} {cuts : List ℤ} {R : Rect} {r0 r1 s0 s1 : ℤ} (hX : X = 2 * H)
    (h : cornersU X H a cuts R r0 r1 s0 s1 = true)
    {q : ℝ} (h1 : (a : ℝ) ≤ 1000000 * q) (h2 : 1000000 * q ≤ last a cuts) (q0 : 0 < q) (q4 : q < 4) {u v u' v' : ℝ}
    (b1 : (dotI R.r1 : ℝ) / 2000000 ≤ u) (b2 : u ≤ dotI R.r0 / 2000000) (b3 : (dotI R.s1 : ℝ) / 2000000 ≤ v) (b4 : v ≤ dotI R.s0 / 2000000)
    (a1 : (r0 : ℝ) / 2000000 ≤ u') (a2 : u' ≤ r1 / 2000000) (a3 : (s0 : ℝ) / 2000000 ≤ v') (a4 : v' ≤ s1 / 2000000) :
    LensPair q (1684156 / 2000000) u v u' v' := by
  simp only [cornersU, Bool.and_eq_true] at h
  obtain ⟨p1, p2, p3, p4⟩ := h
  exact (good_right q0 q4 b1 b2 b3 b4 (cornersR_sound hX p1 h1 h2 q0 q4 a1 a2 a3 a4).symm (cornersR_sound hX p2 h1 h2 q0 q4 a1 a2 a3 a4).symm
    (cornersR_sound hX p3 h1 h2 q0 q4 a1 a2 a3 a4).symm (cornersR_sound hX p4 h1 h2 q0 q4 a1 a2 a3 a4).symm).symm

/-- The chords `r, s` of a point lie in the rectangle, or in its mirror image. -/
def Rect.has (R : Rect) (r s : ℝ) : Prop :=
  (R.r0 : ℝ) ≤ 1000 * r ∧ 1000 * r ≤ R.r1 ∧ (R.s0 : ℝ) ≤ 1000 * s ∧ 1000 * s ≤ R.s1

theorem dot_range {a b : ℤ} {r : ℝ} (r0 : 0 ≤ r) (a0 : 0 ≤ a) (h1 : (a : ℝ) ≤ 1000 * r) (h2 : 1000 * r ≤ b) :
    (dotI b : ℝ) / 2000000 ≤ 1 - r ^ 2 / 2 ∧ 1 - r ^ 2 / 2 ≤ dotI a / 2000000 := by
  have a0' : (0 : ℝ) ≤ a := by exact_mod_cast a0
  simp only [dotI]; push_cast
  constructor
  · rw [div_le_iff₀ (by norm_num)]; nlinarith
  · rw [le_div_iff₀ (by norm_num)]; nlinarith

/-- The Gram determinant for a vector of arbitrary length, and its polar form. -/
theorem normal_polar {x y n z z' : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hn : ‖n‖ = 1) (hz : ‖z‖ = 1) (hz' : ‖z'‖ = 1)
    (nx : ⟪n, x⟫ = 0) (ny : ⟪n, y⟫ = 0) :
    (1 - ⟪x, y⟫ ^ 2) * (⟪z, z'⟫ - ⟪n, z⟫ * ⟪n, z'⟫) =
      ⟪x, z⟫ * ⟪x, z'⟫ + ⟪y, z⟫ * ⟪y, z'⟫ - ⟪x, y⟫ * (⟪x, z⟫ * ⟪y, z'⟫ + ⟪y, z⟫ * ⟪x, z'⟫) := by
  by_cases h : z + z' = 0
  · obtain rfl : z' = -z := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h
    have := normal_part hx hy hn hz nx ny
    simp only [inner_neg_right, real_inner_self_eq_norm_sq, hz]
    linear_combination -this
  have h0 := norm_ne_zero_iff.mpr h
  have a := normal_part hx hy hn hz nx ny
  have b := normal_part hx hy hn hz' nx ny
  have c := normal_part (z := ‖z + z'‖⁻¹ • (z + z')) hx hy hn (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]) nx ny
  have s : ‖z + z'‖ ^ 2 = 2 + 2 * ⟪z, z'⟫ := by rw [norm_add_sq_real, hz, hz']; ring
  simp only [inner_smul_right, inner_add_right] at c
  have c' : (1 - ⟪x, y⟫ ^ 2) * (‖z + z'‖ ^ 2 - (⟪n, z⟫ + ⟪n, z'⟫) ^ 2) = (⟪x, z⟫ + ⟪x, z'⟫) ^ 2 + (⟪y, z⟫ + ⟪y, z'⟫) ^ 2 -
      2 * ⟪x, y⟫ * (⟪x, z⟫ + ⟪x, z'⟫) * (⟪y, z⟫ + ⟪y, z'⟫) := by
    field_simp at c
    linear_combination c
  rw [s] at c'
  linear_combination (c' - a - b) / 2

/-- Two points on the same side with chords in the rectangles are close. -/
theorem same_side {X H a : ℤ} {cuts : List ℤ} {R Q : Rect} (h : cornersOK X H R Q a cuts = true)
    (R0 : 0 ≤ R.r0 ∧ 0 ≤ R.s0) (Q0 : 0 ≤ Q.r0 ∧ 0 ≤ Q.s0) {x y n z z' : V}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hn : ‖n‖ = 1) (hz : ‖z‖ = 1) (hz' : ‖z'‖ = 1) (nx : ⟪n, x⟫ = 0) (ny : ⟪n, y⟫ = 0)
    (h1 : (a : ℝ) ≤ 1000000 * ‖x - y‖ ^ 2) (h2 : 1000000 * ‖x - y‖ ^ 2 ≤ last a cuts) (q0 : 0 < ‖x - y‖ ^ 2) (q4 : ‖x - y‖ ^ 2 < 4)
    (side : 0 ≤ ⟪n, z⟫ * ⟪n, z'⟫)
    (rz : R.has ‖x - z‖ ‖y - z‖ ∨ R.has ‖y - z‖ ‖x - z‖) (rz' : Q.has ‖x - z'‖ ‖y - z'‖ ∨ Q.has ‖y - z'‖ ‖x - z'‖) :
    ‖z - z'‖ ≤ 0.562 := by
  have dot : ∀ a b : V, ‖a‖ = 1 → ‖b‖ = 1 → ⟪a, b⟫ = 1 - ‖a - b‖ ^ 2 / 2 := by
    intro a b ha hb
    rw [norm_sub_sq_real, ha, hb]; ring
  -- the statement for a point in the first position of `R`
  have key : ∀ x y : V, ‖x‖ = 1 → ‖y‖ = 1 → ⟪n, x⟫ = 0 → ⟪n, y⟫ = 0 → (a : ℝ) ≤ 1000000 * ‖x - y‖ ^ 2 →
      1000000 * ‖x - y‖ ^ 2 ≤ last a cuts → 0 < ‖x - y‖ ^ 2 → ‖x - y‖ ^ 2 < 4 → R.has ‖x - z‖ ‖y - z‖ →
      (Q.has ‖x - z'‖ ‖y - z'‖ ∨ Q.has ‖y - z'‖ ‖x - z'‖) → ‖z - z'‖ ≤ 0.562 := by
    intro x y hx hy nx ny h1 h2 q0 q4 rz rz'
    simp only [cornersOK, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hX, p, p'⟩ := h
    have du := dot x z hx hz
    have dv := dot y z hy hz
    have du' := dot x z' hx hz'
    have dv' := dot y z' hy hz'
    have dt := dot x y hx hy
    obtain ⟨c1, c2, c3, c4⟩ := rz
    have u1 := dot_range (norm_nonneg _) R0.1 c1 c2
    have v1 := dot_range (norm_nonneg _) R0.2 c3 c4
    rw [← du] at u1
    rw [← dv] at v1
    set q := ‖x - y‖ ^ 2 with hq
    have G : LensPair q (1684156 / 2000000) ⟪x, z⟫ ⟪y, z⟫ ⟪x, z'⟫ ⟪y, z'⟫ := by
      rcases rz' with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
      · have u2 := dot_range (norm_nonneg _) Q0.1 e1 e2
        have v2 := dot_range (norm_nonneg _) Q0.2 e3 e4
        rw [← du'] at u2
        rw [← dv'] at v2
        exact cornersU_sound hX p h1 h2 q0 q4 u1.1 u1.2 v1.1 v1.2 u2.1 u2.2 v2.1 v2.2
      · have u2 := dot_range (norm_nonneg _) Q0.1 e1 e2
        have v2 := dot_range (norm_nonneg _) Q0.2 e3 e4
        rw [← dv'] at u2
        rw [← du'] at v2
        exact cornersU_sound hX p' h1 h2 q0 q4 u1.1 u1.2 v1.1 v1.2 v2.1 v2.2 u2.1 u2.2
    have qt : q = 2 - 2 * ⟪x, y⟫ := by linarith
    have w1 := normal_sq (normal_part hx hy hn hz nx ny) qt rfl q0 q4
    have w2 := normal_sq (normal_part hx hy hn hz' nx ny) qt rfl q0 q4
    have q4' : 0 < 4 - q := by linarith
    have l : ∀ u v : ℝ, q / 4 - (u + v - 1 - ⟪x, y⟫) - (u + v - 1 - ⟪x, y⟫) ^ 2 / (4 - q) - (u - v) ^ 2 / q = Lq q u v := by
      intro u v
      have : ⟪x, y⟫ = 1 - q / 2 := by linarith
      rw [this, Lq]; field_simp; ring
    rw [l] at w1 w2
    have P := normal_polar hx hy hn hz hz' nx ny
    have s : √(Lq q ⟪x, z⟫ ⟪y, z⟫) * √(Lq q ⟪x, z'⟫ ⟪y, z'⟫) = ⟪n, z⟫ * ⟪n, z'⟫ := by
      rw [← w1, ← w2, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, ← abs_mul, abs_of_nonneg side]
    have E : ⟪z, z'⟫ = Ph q ⟪x, z⟫ ⟪y, z⟫ ⟪x, z'⟫ ⟪y, z'⟫ := by
      rw [Ph, s]
      have t : ⟪x, y⟫ = 1 - q / 2 := by linarith
      rw [t] at P
      generalize ⟪x, z⟫ = u at P ⊢
      generalize ⟪y, z⟫ = v at P ⊢
      generalize ⟪x, z'⟫ = u' at P ⊢
      generalize ⟪y, z'⟫ = v' at P ⊢
      generalize ⟪n, z⟫ * ⟪n, z'⟫ = ww at P ⊢
      field_simp
      linear_combination 4 * P
    have m := G.2.2
    rw [← E, dot z z' hz hz'] at m
    refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    norm_num at m ⊢
    linarith
  rcases rz with rz | rz
  · exact key x y hx hy nx ny h1 h2 q0 q4 rz rz'
  · rw [norm_sub_rev] at h1 h2 q0 q4
    exact key y x hy hx ny nx h1 h2 q0 q4 rz rz'.symm

end T28.Two
