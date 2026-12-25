import T28.HullCertPB12k
import T28.HullCertPB12kT0

/-! # All hulls of the list B12k (written by nine/libB.sh) -/
set_option maxRecDepth 100000
namespace T28.HC1.PB12kX
def L : List Nat := HC1.PB12kT0.L ++ (HC1.PB12k.L)
theorem all (h07 : Known) : ∀ k ∈ L, Gen.NoHull (Gen.hullAt Gen.B12k.HL k) := nh_app (HC1.PB12kT0.all h07) (HC1.PB12k.all h07)
end T28.HC1.PB12kX
#print axioms T28.HC1.PB12kX.all
