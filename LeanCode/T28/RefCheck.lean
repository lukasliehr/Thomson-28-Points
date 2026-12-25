import T28.RefData
import T28.Mask

/-! Certificate C01 of the blueprint: the kernel checks for the reference configuration. -/

namespace T28.Ref
set_option maxRecDepth 100000

theorem wide_ok : wideCheck = true := by decide +kernel
theorem mid_ok : midCheck = true := by decide +kernel
theorem digit_ok : digitCheck = true := by decide +kernel
theorem pair_ok : pairCheck = true := by decide +kernel

theorem isEdge_row : ∀ i j : Fin 28, isEdge i j = CaseGeometry.adjacent refRow i j := by decide +kernel
theorem refRow_symm : ∀ i j : Fin 28, CaseGeometry.adjacent refRow i j = CaseGeometry.adjacent refRow j i := by decide +kernel
theorem refRow_diag : ∀ i : Fin 28, CaseGeometry.adjacent refRow i i = false := by decide +kernel
theorem isEdge_card : (Finset.univ.filter fun p : Fin 28 × Fin 28 => p.1 < p.2 ∧ isEdge p.1 p.2 = true).card = 78 := by
  decide +kernel

end T28.Ref
