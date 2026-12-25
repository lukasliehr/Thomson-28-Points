import T28.HullCertPB22k

/-! # All hulls of the list B22k (written by nine/libB.sh) -/
set_option maxRecDepth 100000
namespace T28.HC1.PB22kX
def L : List Nat := HC1.PB22k.L
theorem all (h07 : Known) : ∀ k ∈ L, Gen.NoHull (Gen.hullAt Gen.B22k.HL k) := HC1.PB22k.all h07
end T28.HC1.PB22kX
#print axioms T28.HC1.PB22kX.all
