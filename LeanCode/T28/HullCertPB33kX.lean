import T28.HullCertPB33k

/-! # All hulls of the list B33k (written by nine/libB.sh) -/
set_option maxRecDepth 100000
namespace T28.HC1.PB33kX
def L : List Nat := HC1.PB33k.L
theorem all (h07 : Known) : ∀ k ∈ L, Gen.NoHull (Gen.hullAt Gen.B33k.HL k) := HC1.PB33k.all h07
end T28.HC1.PB33kX
#print axioms T28.HC1.PB33kX.all
