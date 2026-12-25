import T28.OnePV219_0
import T28.Cov219
import T28.CovDef

/-! All pieces of the hull number 219. Made by `work/final/cov/genmain.py`. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false
namespace T28.Cov
open T28.One T28.One.K
theorem X219_0 (h : PieceAll) : Excl R219 P219_0.st := h.excl R219_ok P_V219_0_ok rfl
theorem X219 (h : PieceAll) : ∀ p ∈ P219, Excl R219 p.st := (List.forall_mem_cons.mpr ⟨X219_0 h, (List.forall_mem_nil _)⟩)
end T28.Cov
#print axioms T28.Cov.X219
