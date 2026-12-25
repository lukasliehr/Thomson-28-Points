import T28.GenNineUse
import T28.HullCertFinal9

/-! # The test with nine labels excludes hulls of minimizers -/

namespace T28.Gen

theorem none9 (h07 : Known) : None9 T28.HC9.test := fun _ hY A _ _ _ h g => T28.HC9.hull9_none h07 hY A h g

end T28.Gen
#print axioms T28.Gen.none9
