import T28.HullCertPB13S
import T28.HullCertPFree
import T28.HullCertPB13F1
import T28.HullCertPB13H1
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T28.HC1.PB13
open T28.Cls T28.HC1 T28.Face T28.Face.K

theorem lib : LibOK C P 756 := lib_ok (fun i h => (base_join (base_join (base_join (base_join (base_join (base_join (base_join N0 N40) N80) N120) N160) N200) N240) N280) i (Nat.zero_le _) h) ord
theorem n0 (h07 : Known) : ∀ k ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], Gen.NoHull (Gen.hullAt Gen.B13.HL k) := no_hulls h07 ok lib hth Gen.B13.good (by decide +kernel) h0
theorem n10 (h07 : Known) : ∀ k ∈ [10, 11, 12, 13, 14, 15, 16, 17, 18, 19], Gen.NoHull (Gen.hullAt Gen.B13.HL k) := no_hulls h07 ok lib hth Gen.B13.good (by decide +kernel) h10
theorem n20 (h07 : Known) : ∀ k ∈ [20, 21, 22, 23, 24, 25, 26, 27, 28, 29], Gen.NoHull (Gen.hullAt Gen.B13.HL k) := no_hulls h07 ok lib hth Gen.B13.good (by decide +kernel) h20
theorem n30 (h07 : Known) : ∀ k ∈ [30, 31, 32, 33, 34, 35, 36, 37, 38, 39], Gen.NoHull (Gen.hullAt Gen.B13.HL k) := no_hulls h07 ok lib hth Gen.B13.good (by decide +kernel) h30
def L : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] ++ ([10, 11, 12, 13, 14, 15, 16, 17, 18, 19] ++ ([20, 21, 22, 23, 24, 25, 26, 27, 28, 29] ++ ([30, 31, 32, 33, 34, 35, 36, 37, 38, 39])))
theorem all (h07 : Known) : ∀ k ∈ L, Gen.NoHull (Gen.hullAt Gen.B13.HL k) := (nh_app (n0 h07) (nh_app (n10 h07) (nh_app (n20 h07) (n30 h07))))
end T28.HC1.PB13
#print axioms T28.HC1.PB13.all
