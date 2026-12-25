import T28.TwoStep
import T28.TwoS10
import T28.TwoSupport
import T28.TwoNC0
import T28.TwoNC1
import T28.TwoNC2
import T28.TwoNC3

/-! S19: the cap height 0.838, from the energy with three marks in the supporting plane of least height. -/
noncomputable section
namespace T28.Two
open Finset
open scoped RealInnerProductSpace

theorem sC1 : stepOK nodeC1 nodeC0 (562/1000) (9605/1000000) (nodeC0.q / 2^60) (5893) 1024 1020 (15209) 1024 1020 = true := by
  decide +kernel

theorem sC2 : stepOK nodeC2 nodeC1 (562/1000) (9288/1000000) (nodeC2.q / 2^60) (847) 1024 1035 (5893) 1024 1020 = true := by
  decide +kernel

theorem sC3 : stepOK nodeC3 nodeC2 (562/1000) (3000/1000000) (nodeC3.q / 2^60) (248) 1024 1049 (847) 1024 1035 = true := by
  decide +kernel

theorem s19 (h7 : S07) : S19 := by
  intro Y hY
  by_contra no
  obtain ⟨hU, sp⟩ := h7 Y hY
  have sep : ∀ i j, i ≠ j → 562/1000 ≤ ‖Y i - Y j‖ := fun i j h => by
    have := (sp i j h).le; rw [chord] at this; norm_num at this ⊢; exact this
  obtain ⟨n, H, hn, h0, h1, top, a, inj, ha⟩ := least_support (by norm_num) (s10 Y hY.1 hU.le) no
  have side : ∀ j, ((562/1000 : ℚ) : ℝ) ≤ ‖Y (a j) - Y (a (j+1))‖ := fun j => by
    have := sep _ _ (inj.ne ((by decide : ∀ j : Fin 3, j ≠ j + 1) j))
    push_cast; exact this
  have S := @step Y hY hU.le sep n hn a inj H top ha (562/1000)
  rcases le_total H (nodeC1.h / nodeC1.N) with h | h
  · refine S side (.of2 nodeC1_fst nodeC1_snd) (.of2 nodeC0_fst nodeC0_snd) nodeC1_side nodeC0_side sC1 ?_ h
    rw [show nodeC0.h = 4183 from rfl, show nodeC0.N = 5065 from rfl]; norm_num at h0 ⊢; linarith
  rcases le_total H (nodeC2.h / nodeC2.N) with h' | h'
  · exact S side (.of2 nodeC2_fst nodeC2_snd) (.of2 nodeC1_fst nodeC1_snd) nodeC2_side nodeC1_side sC2 h h'
  · refine S side (.of2 nodeC3_fst nodeC3_snd) (.of2 nodeC2_fst nodeC2_snd) nodeC3_side nodeC2_side sC3 h' ?_
    rw [show nodeC3.h = 3735 from rfl, show nodeC3.N = 4457 from rfl]; norm_num at h1 ⊢; linarith

end T28.Two
