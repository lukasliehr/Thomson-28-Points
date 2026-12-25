import T28.TwoS07
import T28.TwoSep4

/-! The separation 0.563, from the separation 0.562 of S07. -/
noncomputable section
namespace T28.Two
open scoped RealInnerProductSpace

theorem sep4_p : sep4.p0 :: sep4.rows.map PairRow.p = serP ∧ sep4.S = serS := by decide +kernel

/-- The separation of S07 for the free points improves the separation of the marked pair. -/
theorem sep563 (h7 : S07) : ∀ Y, minimizes Y → ∀ i j, i ≠ j → 0.563 < chord Y i j := by
  intro Y hY i j hij
  by_contra no
  push Not at no
  have hy := hY.1.2
  have hU := (h7 Y hY).1.le
  have low := (h7 Y hY).2
  have d1 : ‖Y i - Y j‖ ≤ 0.563 := no
  have d2 : 0.562 < ‖Y i - Y j‖ := low i j hij
  have t0 : -1 < ⟪Y i, Y j⟫ := by rw [inner_eq_chord hy]; nlinarith
  refine absurd (pair_excluded sep4_scal (G := sep4G) (by
    intro m hm; interval_cases m
    · exact sep4_free0
    · exact sep4_free1
    · exact sep4_free2
    · exact sep4_free3
    · exact sep4_free4) (by decide) hY (by rw [pv_eq sep4_p]; exact ser_le hY.1) hij t0 ?_ ?_ ?_) (not_lt.mpr hU)
  · rw [inner_eq_chord hy]; simp only [sep4]; push_cast; nlinarith
  · rw [inner_eq_chord hy]; simp only [sep4]; push_cast; nlinarith
  · intro z za zb
    have h1 : 0.562 < ‖Y i - Y z‖ := low i z za.symm
    have h2 : 0.562 < ‖Y j - Y z‖ := low j z zb.symm
    left; constructor <;> simp only [sep4G] <;> push_cast <;> linarith

end T28.Two
