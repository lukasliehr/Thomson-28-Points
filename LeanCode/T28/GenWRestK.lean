import T28.GenPlan
import T28.GenWJs12k
import T28.GenWJ13
import T28.GenWJs22k
import T28.GenWJ23
import T28.GenWJ32
import T28.GenWJs33k

/-! # The six classes that are searched from a vertex of degree 7; 12, 22 and 33 with the smaller tables -/
namespace T28.GenW
open T28.Cls

theorem restK (h07 : Known) (FL : List ℕ) : Gen.Rest FL where
  c12 := done12 h07 FL
  c13 := done13 h07 FL
  c22 := done22 h07 FL
  c23 := done23 h07 FL
  c32 := done32 h07 FL
  c33 := done33 h07 FL
end T28.GenW
#print axioms T28.GenW.done12
#print axioms T28.GenW.done13
#print axioms T28.GenW.done22
#print axioms T28.GenW.done23
#print axioms T28.GenW.done32
#print axioms T28.GenW.done33
#print axioms T28.GenW.restK
