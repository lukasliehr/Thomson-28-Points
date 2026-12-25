import T28.TwoLensCheck
import T28.TwoWitSound

/-! A pair certificate with different bounds for two of the free points. -/
noncomputable section
namespace T28.Two
open Finset Zonal
open scoped RealInnerProductSpace

/-- The term of the free point `z`. -/
def frv (D : PairData) (Y : Config) (i j z : Label) : ℝ :=
  freeTerm 15 (shv D ⟪Y i, Y j⟫) (fcv D ⟪Y i, Y j⟫) ⟪Y i, Y j⟫ ⟪Y i, Y z⟫ ⟪Y j, Y z⟫ ‖Y i - Y z‖ ‖Y j - Y z‖

theorem kap3_sound {D : PairData} {k1 k2 k3 : List ℤ} (h : kap3 D k1 k2 k3 5 = true) (hS : 0 < D.S) (hL : D.a < D.b)
    {t : ℝ} (ta : 0 ≤ xa D t) (tb : 0 ≤ xb D t) :
    24 * kpv (D.withKap k1) t + kpv (D.withKap k2) t + kpv (D.withKap k3) t ≤ 26 * kpv D t := by
  have S0 : (0 : ℝ) < D.S := Int.cast_pos.mpr hS
  have L0 : (0 : ℝ) < D.b - D.a := by have : (D.a : ℝ) < D.b := Int.cast_lt.mpr hL; linarith
  have k : ∀ m < 5, 24 * (k1.getD m 0 : ℝ) + k2.getD m 0 + k3.getD m 0 ≤ 26 * D.kap.getD m 0 := by
    simp only [kap3, Bool.and_eq_true, decide_eq_true_eq] at h
    intro m hm
    interval_cases m <;> first | exact_mod_cast h.1 | exact_mod_cast h.2.1 | exact_mod_cast h.2.2.1 | exact_mod_cast h.2.2.2.1 | exact_mod_cast h.2.2.2.2.1
  have s := sum_le_sum fun m (hm : m ∈ range 5) => mul_le_mul_of_nonneg_left (k m (mem_range.mp hm)) (bw_nonneg ta tb m)
  have e1 : 26 * kpv D t = (∑ m ∈ range 5, bw (xa D t) (xb D t) m * (26 * D.kap.getD m 0)) / (D.S * (D.b - D.a) ^ 4) := by
    rw [kpv, ← mul_div_assoc, mul_sum]; congr 1; exact sum_congr rfl fun m _ => by ring
  have a : ∀ k : List ℤ, kpv (D.withKap k) t = (∑ m ∈ range 5, bw (xa D t) (xb D t) m * (k.getD m 0 : ℝ)) / (D.S * (D.b - D.a) ^ 4) :=
    fun _ => rfl
  have e2 : 24 * kpv (D.withKap k1) t + kpv (D.withKap k2) t + kpv (D.withKap k3) t =
      (∑ m ∈ range 5, bw (xa D t) (xb D t) m * (24 * (k1.getD m 0 : ℝ) + k2.getD m 0 + k3.getD m 0)) / (D.S * (D.b - D.a) ^ 4) := by
    rw [a, a, a, ← mul_div_assoc, ← add_div, ← add_div, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    congr 1; exact sum_congr rfl fun m _ => by ring
  rw [e1, e2]
  exact div_le_div_of_nonneg_right s (by positivity)

/-- The bound of a certificate for one free point. -/
theorem frv_ge {X H : ℤ} {n : ℕ} {D : PairData} {G : Grid} {cuts k : List ℤ} (hsc : pairScal X H n D cuts = true)
    (hf : ∀ m < 5, pairFree G (D.withKap k) m = true) (he : 2 * G.d < G.e) {Y : Config} (hY : admissible Y) {i j z : Label}
    (zi : z ≠ i) (zj : z ≠ j) (ha : (D.a : ℝ) ≤ D.Dt * ⟪Y i, Y j⟫) (hb : D.Dt * ⟪Y i, Y j⟫ ≤ D.b)
    (hz : ((G.a1 : ℝ) ≤ G.d * ‖Y i - Y z‖ ∧ (G.a2 : ℝ) ≤ G.d * ‖Y j - Y z‖) ∨
      ((G.a1 : ℝ) ≤ G.d * ‖Y j - Y z‖ ∧ (G.a2 : ℝ) ≤ G.d * ‖Y i - Y z‖)) :
    -kpv (D.withKap k) ⟪Y i, Y j⟫ ≤ frv D Y i j z := by
  obtain ⟨hS, -, hT, hL, -, -, hD, -, -⟩ := pairScal_sound hsc
  have hy := hY.2
  have ta : 0 ≤ xa D ⟪Y i, Y j⟫ := by rw [xa]; linarith
  have tb : 0 ≤ xb D ⟪Y i, Y j⟫ := by rw [xb]; linarith
  have r0 := chord_pos hY zi.symm
  have s0 := chord_pos hY zj.symm
  have up : ∀ w, (G.d : ℝ) * ‖Y w - Y z‖ < G.e := by
    intro w
    have a := chord_le hy w z
    have b : (2 * G.d : ℝ) < G.e := by exact_mod_cast he
    have : (G.d : ℝ) * ‖Y w - Y z‖ ≤ G.d * 2 := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _)
    linarith
  rw [frv]
  rw [inner_eq_chord hy i z, inner_eq_chord hy j z]
  have e : ∀ t u v r s, freeTerm 15 (shv (D.withKap k) t) (fcv (D.withKap k) t) t u v r s = freeTerm 15 (shv D t) (fcv D t) t u v r s :=
    fun _ _ _ _ _ => rfl
  rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := free_point (D := D.withKap k) hf hD hS hT hL ta tb r0 s0 h1 (up i) h2 (up j)
    rw [e] at this
    linarith
  · have := free_point (D := D.withKap k) hf hD hS hT hL ta tb s0 r0 h1 (up j) h2 (up i)
    rw [e, freeTerm_symm] at this
    linarith

theorem pair_three {X H : ℤ} {n : ℕ} {D : PairData} {cuts k1 k2 k3 : List ℤ}
    (hsc : pairScal X H n D cuts = true) (hk : kap3 D k1 k2 k3 5 = true) {Y : Config} (hY : minimizes Y)
    (hp : ∀ i j, i ≠ j → hs 15 (pv D) ⟪Y i, Y j⟫ ≤ ‖Y i - Y j‖⁻¹) {i j : Label} (hij : i ≠ j)
    (h0 : -1 < ⟪Y i, Y j⟫) (ha : (D.a : ℝ) ≤ D.Dt * ⟪Y i, Y j⟫) (hb : D.Dt * ⟪Y i, Y j⟫ ≤ D.b)
    {z z' : Label} (zz : z ≠ z') (zi : z ≠ i) (zj : z ≠ j) (zi' : z' ≠ i) (zj' : z' ≠ j)
    (f1 : ∀ a, a ≠ i → a ≠ j → a ≠ z → a ≠ z' → -kpv (D.withKap k1) ⟪Y i, Y j⟫ ≤ frv D Y i j a)
    (f2 : -kpv (D.withKap k2) ⟪Y i, Y j⟫ ≤ frv D Y i j z) (f3 : -kpv (D.withKap k3) ⟪Y i, Y j⟫ ≤ frv D Y i j z') : U < energy Y := by
  obtain ⟨hS, hR, hT, hL, hm, hE, hD, hρ, hq⟩ := pairScal_sound hsc
  have hy := hY.1.2
  have d0 : 0 < ‖Y i - Y j‖ := chord_pos hY.1 hij
  have te : ⟪Y i, Y j⟫ = 1 - ‖Y i - Y j‖ ^ 2 / 2 := inner_eq_chord hy i j
  have t1 : ⟪Y i, Y j⟫ < 1 := by rw [te]; nlinarith [sq_pos_of_pos d0]
  have hc : Real.cos (Real.arccos ⟪Y i, Y j⟫) = ⟪Y i, Y j⟫ := Real.cos_arccos h0.le t1.le
  have hs0 : 0 < Real.sin (Real.arccos ⟪Y i, Y j⟫) :=
    Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr t1) (Real.arccos_lt_pi.mpr h0)
  have ta : 0 ≤ xa D ⟪Y i, Y j⟫ := by rw [xa]; linarith
  have tb : 0 ≤ xb D ⟪Y i, Y j⟫ := by rw [xb]; linarith
  obtain ⟨c0, q⟩ := hq _ _ ta tb hc
  have T := two_marks hY hij 15 (by norm_num) (pv D) hp (shv D ⟪Y i, Y j⟫) (rhv D)
    (fun l hl => ⟨(hρ l hl).1, (hρ l hl).2.imp id fun a => a _⟩) (fcv D ⟪Y i, Y j⟫) h0 hc hs0
  have m0 : (0 : ℝ) < D.mu / D.E := div_pos (Int.cast_pos.mpr hm) (Int.cast_pos.mpr hE)
  have tan := tangent_inv d0 m0
  rw [← te] at tan
  have co : 0 ≤ 1 + fcv D ⟪Y i, Y j⟫ * (1 + ⟪Y i, Y j⟫) := by nlinarith
  have tan := mul_le_mul_of_nonneg_left tan co
  have K := kap3_sound hk hS hL ta tb
  have zm : z ∈ ({i, j} : Finset Label)ᶜ := by simp [zi, zj]
  have zm' : z' ∈ (({i, j} : Finset Label)ᶜ).erase z := by simp [zi', zj', zz.symm]
  have S1 := add_sum_erase _ (frv D Y i j) zm
  have S2 := add_sum_erase _ (frv D Y i j) zm'
  have S3 : ∑ x ∈ ((({i, j} : Finset Label)ᶜ).erase z).erase z', -kpv (D.withKap k1) ⟪Y i, Y j⟫ ≤
      ∑ x ∈ ((({i, j} : Finset Label)ᶜ).erase z).erase z', frv D Y i j x := sum_le_sum fun x hx => by
    simp only [mem_erase, mem_compl, mem_insert, mem_singleton, not_or] at hx
    exact f1 x hx.2.2.1 hx.2.2.2 hx.2.1 hx.1
  have card : ((((({i, j} : Finset Label)ᶜ).erase z).erase z')).card = 24 := by
    rw [card_erase_of_mem zm', card_erase_of_mem zm, others_card hij]
  rw [sum_const, card, nsmul_eq_mul] at S3
  push_cast at S3
  change _ + ∑ x ∈ ({i, j} : Finset Label)ᶜ, frv D Y i j x ≤ _ at T
  linarith

end T28.Two
