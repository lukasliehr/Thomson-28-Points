import T28.All
import T28.CovEnd
import T28.GenWRestK
import T28.GenFive

/-! # The main theorem without hypotheses -/
namespace T28

theorem thomson28 : Thm28 := thomson28_of ⟨Gen.left5 known28, GenW.restK known28 _, Cov.snear_all known28 s09⟩

end T28
#print axioms T28.thomson28
