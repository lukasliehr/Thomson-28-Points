import T28.CovNear
import T28.OneRow226

/-! # The data `R226`, `t226` of the pieces belong to the reference configuration in the labels of `conf` -/
set_option maxRecDepth 100000
namespace T28.Cov
open T28.One T28.Ref

theorem rr226 : RefRow R226 t226 := ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
theorem gR_le : K.gR ≤ 174 := by decide +kernel
end T28.Cov
#print axioms T28.Cov.rr226
