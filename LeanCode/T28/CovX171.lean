import T28.OnePV171_0
import T28.Cov171
import T28.CovDef

/-! All pieces of the hull number 171. Made by `work/final/cov/genmain.py`. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false
namespace T28.Cov
open T28.One T28.One.K
theorem X171_0 (h : PieceAll) : Excl R171 P171_0.st := h.excl R171_ok P_V171_0_ok rfl
theorem X171 (h : PieceAll) : ∀ p ∈ P171, Excl R171 p.st := (List.forall_mem_cons.mpr ⟨X171_0 h, (List.forall_mem_nil _)⟩)
end T28.Cov
#print axioms T28.Cov.X171
