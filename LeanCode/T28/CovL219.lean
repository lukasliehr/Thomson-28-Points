import T28.CovList
import T28.CovSound
import T28.Cov219
import T28.HullCertPR219

/-! The start boxes of a minimizer with the hull number 219, from the tree of the long edges. Made by `work/final/cov/genmain.py`. -/
set_option maxRecDepth 100000
namespace T28.Cov
open CaseGeometry T28.One T28.Ref
theorem long219 (h07 : Known) : Starts R219.adj R219 (S219.map K.Se.c) :=
  Starts.of_rowList ⟨by decide +kernel, by decide +kernel⟩ (HC1.PR219.list h07) (by decide +kernel)
end T28.Cov
#print axioms T28.Cov.long219
