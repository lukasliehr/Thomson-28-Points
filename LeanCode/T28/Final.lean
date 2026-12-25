import T28.Main
import T28.RefMain
import T28.GenBaseOf

/-! # The main theorem from the statements on the hulls

The facts on minimizers (`Known`, `S09`) follow from the reference configuration, whose energy is below the threshold `U`. -/
namespace T28

theorem s07 : S07 := Two.s07 Ref.exists_below
theorem known28 : Known := known s07
theorem s09 : S09 := Two.s09 s07

/-- `FL`: the hulls that are left; `hs`: every minimizer has one of them; `ho`: only the reference hull is possible; `hn`: then the
minimizer is near the reference configuration. -/
theorem main_of_hulls {FL : List ℕ} (hs : SHull FL) (ho : SOut FL) (hn : SNear) : Thm28 := main S06_proof known28.s19 hs ho hn

end T28
#print axioms T28.main_of_hulls
