import T28.OnePV213_0
import T28.Cov213
import T28.CovDef

/-! All pieces of the hull number 213. Made by `work/final/cov/genmain.py`. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false
namespace T28.Cov
open T28.One T28.One.K
theorem X213_0 (h : PieceAll) : Excl R213 P213_0.st := h.excl R213_ok P_V213_0_ok rfl
theorem X213 (h : PieceAll) : ∀ p ∈ P213, Excl R213 p.st := (List.forall_mem_cons.mpr ⟨X213_0 h, (List.forall_mem_nil _)⟩)
end T28.Cov
#print axioms T28.Cov.X213
