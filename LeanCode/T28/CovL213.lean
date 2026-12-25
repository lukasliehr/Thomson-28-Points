import T28.CovList
import T28.CovSound
import T28.Cov213
import T28.HullCertPR213

/-! The start boxes of a minimizer with the hull number 213, from the tree of the long edges. Made by `work/final/cov/genmain.py`. -/
set_option maxRecDepth 100000
namespace T28.Cov
open CaseGeometry T28.One T28.Ref
theorem long213 (h07 : Known) : Starts R213.adj R213 (S213.map K.Se.c) :=
  Starts.of_rowList ⟨by decide +kernel, by decide +kernel⟩ (HC1.PR213.list h07) (by decide +kernel)
end T28.Cov
#print axioms T28.Cov.long213
