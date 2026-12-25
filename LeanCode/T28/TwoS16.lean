import T28.TwoStep
import T28.TwoS19
import T28.TwoNA0
import T28.TwoNA1
import T28.TwoNA2
import T28.TwoNA3
import T28.TwoNA4

/-! S16: three points in a supporting plane do not have three distances of at least 0.9. -/
noncomputable section
namespace T28.Two
open Finset
open scoped RealInnerProductSpace

/-- Three points of the sphere in a plane at the height `d`. -/
theorem sides_le {n p q r : V} {d : ℝ} (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (np : ⟪n, p⟫ = d) (nq : ⟪n, q⟫ = d) (nr : ⟪n, r⟫ = d) :
    ‖p - q‖^2 + ‖q - r‖^2 + ‖r - p‖^2 ≤ 9 - 9 * d^2 := by
  have h := sq_nonneg ‖p + q + r - (3 * d) • n‖
  rw [norm_sub_sq_real, norm_add_sq_real, norm_add_sq_real, inner_add_left, inner_smul_right, inner_add_left, inner_add_left,
    norm_smul, hn, hp, hq, hr, Real.norm_eq_abs, mul_one, sq_abs, real_inner_comm n p, real_inner_comm n q, real_inner_comm n r,
    np, nq, nr] at h
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, hp, hq, hr, real_inner_comm p r]
  linarith

theorem sA1 : stepOK nodeA1 nodeA0 (9/10) (10812/1000000) (nodeA0.q / 2^60) (8663) 1024 1674 (14630) 1024 1674 = true := by
  decide +kernel

theorem sA2 : stepOK nodeA2 nodeA1 (9/10) (10429/1000000) (nodeA1.q / 2^60) (9979) 1024 1702 (8663) 1024 1674 = true := by
  decide +kernel

theorem sA3 : stepOK nodeA3 nodeA2 (9/10) (9483/1000000) (nodeA2.q / 2^60) (12344) 1024 1730 (9979) 1024 1702 = true := by
  decide +kernel

theorem sA4 : stepOK nodeA4 nodeA3 (9/10) (6177/1000000) (nodeA3.q / 2^60) (14901) 1024 1756 (12344) 1024 1730 = true := by
  decide +kernel

theorem s16 (h7 : S07) : S16 := by
  intro Y hY n d hn top i j k ij jk ki ni nj nk
  by_contra no
  push Not at no
  obtain ⟨c1, c2, c3⟩ := no
  obtain ⟨hU, sp⟩ := h7 Y hY
  have hy := hY.1.2
  have sep : ∀ i j, i ≠ j → 562/1000 ≤ ‖Y i - Y j‖ := fun i j h => by
    have := (sp i j h).le; rw [chord] at this; norm_num at this ⊢; exact this
  obtain ⟨l, hl⟩ := s19 h7 Y hY n hn
  have d0 : 0.838 < d := hl.trans_le (top l)
  have d1 : d ≤ 0.8545 := by
    have h := sides_le hn (hy i) (hy j) (hy k) ni nj nk
    rw [chord] at c1 c2 c3
    have := pow_le_pow_left₀ (by norm_num) c1 2
    have := pow_le_pow_left₀ (by norm_num) c2 2
    have := pow_le_pow_left₀ (by norm_num) c3 2
    nlinarith
  set a : Fin 3 → Label := ![i, j, k] with ha
  have inj : Function.Injective a := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [eq_comm]
  have ht : ∀ x, ⟪n, Y (a x)⟫ = d := fun x => by fin_cases x <;> simp [ha, ni, nj, nk]
  have side : ∀ x, ((9/10 : ℚ) : ℝ) ≤ ‖Y (a x) - Y (a (x+1))‖ := fun x => by
    rw [chord] at c1 c2 c3
    push_cast
    fin_cases x <;> [skip; skip; skip] <;> simp [ha] <;> linarith
  have S := @step Y hY hU.le sep n hn a inj d top ht (9/10)
  rcases le_total d (nodeA1.h / nodeA1.N) with h | h
  · refine S side (.of nodeA1_ok) (.of nodeA0_ok) nodeA1_side nodeA0_side sA1 ?_ h
    rw [show nodeA0.h = 364 from rfl, show nodeA0.N = 436 from rfl]; norm_num at d0 ⊢; linarith
  rcases le_total d (nodeA2.h / nodeA2.N) with h' | h'
  · exact S side (.of nodeA2_ok) (.of nodeA1_ok) nodeA2_side nodeA1_side sA2 h h'
  rcases le_total d (nodeA3.h / nodeA3.N) with h3 | h3
  · exact S side (.of nodeA3_ok) (.of nodeA2_ok) nodeA3_side nodeA2_side sA3 h' h3
  · refine S side (.of nodeA4_ok) (.of nodeA3_ok) nodeA4_side nodeA3_side sA4 h3 (d1.trans ?_)
    rw [show nodeA4.h = 576 from rfl, show nodeA4.N = 674 from rfl]; norm_num

end T28.Two
