import T28.Final
import T28.CovNear
import T28.GenPlan

/-! # The main theorem from the parts that are still open

At the end `Open` has no field any more; then `thomson28_of ⟨..⟩` is the theorem of `Showcase.lean`. -/
namespace T28

/-- The proof for any list `FL` of hulls that are left: `rows` the hull of every minimizer is in the list, `out` all rows but the reference hull are
impossible, `near` a minimizer with the reference hull is near the reference configuration. -/
theorem thomson28_of_list {FL : List ℕ} (rows : Gen.AllRows FL) (out : SOut FL) (near : SNear) : Thm28 := main_of_hulls rows out near

/-- What is not proved yet. -/
structure Open : Prop where
  /-- the hulls 171, 211, 213, 219, 225 of the list `A` are impossible -/
  five : Gen.Left5
  /-- the classes 12, 13, 22, 23, 32, 33 give only the reference hull -/
  rest : Gen.Rest Gen.Ref1
  /-- the pieces of the reference hull -/
  near : SNear

theorem thomson28_of (H : Open) : Thm28 := thomson28_of_list (Gen.all_rows known28 H.five H.rest) SOut.one H.near

end T28
#print axioms T28.thomson28_of
