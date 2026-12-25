import T28.CovList
import T28.CovSound
import T28.Cov226
import T28.HullCertPR226

/-! The start boxes of a minimizer with the hull number 226, from the tree of the long edges. Made by `work/final/cov/genmain.py`. -/
set_option maxRecDepth 100000
namespace T28.Cov
open CaseGeometry T28.One T28.Ref
theorem long226 (h07 : Known) : Starts refRow R226 (S226.map K.Se.c) :=
  Starts.of_rowList ⟨by decide +kernel, by decide +kernel⟩ (HC1.PR226.list h07) (by decide +kernel)
end T28.Cov
#print axioms T28.Cov.long226
