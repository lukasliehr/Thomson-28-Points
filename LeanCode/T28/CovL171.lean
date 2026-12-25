import T28.CovList
import T28.CovSound
import T28.Cov171
import T28.HullCertPR171

/-! The start boxes of a minimizer with the hull number 171, from the tree of the long edges. Made by `work/final/cov/genmain.py`. -/
set_option maxRecDepth 100000
namespace T28.Cov
open CaseGeometry T28.One T28.Ref
theorem long171 (h07 : Known) : Starts R171.adj R171 (S171.map K.Se.c) :=
  Starts.of_rowList ⟨by decide +kernel, by decide +kernel⟩ (HC1.PR171.list h07) (by decide +kernel)
end T28.Cov
#print axioms T28.Cov.long171
