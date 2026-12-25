import T28.GenListA
import T28.CovOut171
import T28.GenFive171
import T28.CovOut211
import T28.GenFive211
import T28.CovOut213
import T28.GenFive213
import T28.CovOut219
import T28.GenFive219
import T28.CovOut225
import T28.GenFive225

/-! # The five hulls 171, 211, 213, 219, 225 of the list `A` are impossible for a minimizer

`T28.Cov.out<k>` speaks about the row `R<k>.adj` (labels 0 to 27 in the order of the list); here it is moved to the hull `hullAt A.HL k`. -/
set_option maxRecDepth 100000
noncomputable section
namespace T28.Gen
open CaseGeometry

theorem noHull_of_out (h07 : Known) {F r : ℕ} {l : List ℕ} (c : rowChk F r l = true) (o : Out r) : NoHull F := by
  intro Y hY A h7 fit
  obtain ⟨q, hq, hr⟩ := RowOr.ends h07 (FL := [r]) (.inl ⟨r, List.mem_singleton.mpr rfl, l, c⟩) Y hY A h7 fit
  rw [List.mem_singleton.mp hq] at hr
  exact o Y hY A hr

theorem left5 (h07 : Known) : Left5 where
  h171 := noHull_of_out h07 five171 (Cov.out171 h07)
  h211 := noHull_of_out h07 five211 (Cov.out211 h07)
  h213 := noHull_of_out h07 five213 (Cov.out213 h07)
  h219 := noHull_of_out h07 five219 (Cov.out219 h07)
  h225 := noHull_of_out h07 five225 (Cov.out225 h07)
end T28.Gen
#print axioms T28.Gen.left5
