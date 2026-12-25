import T28.HullCertPB32S
import T28.HullCertPFree
import T28.HullCertPB32F1
import T28.HullCertPB32H1
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T28.HC1.PB32
open T28.Cls T28.HC1 T28.Face T28.Face.K

theorem lib : LibOK C P 711 := lib_ok (fun i h => (base_join (base_join (base_join (base_join (base_join N0 N40) N80) N120) N160) N200) i (Nat.zero_le _) h) ord
theorem n0 (h07 : Known) : ∀ k ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], Gen.NoHull (Gen.hullAt Gen.B32.HL k) := no_hulls h07 ok lib hth Gen.B32.good (by decide +kernel) h0
theorem n10 (h07 : Known) : ∀ k ∈ [10, 11, 12, 13, 14, 15, 16, 17, 18, 19], Gen.NoHull (Gen.hullAt Gen.B32.HL k) := no_hulls h07 ok lib hth Gen.B32.good (by decide +kernel) h10
theorem n20 (h07 : Known) : ∀ k ∈ [20, 21, 22, 23, 24, 25, 26, 27, 28, 29], Gen.NoHull (Gen.hullAt Gen.B32.HL k) := no_hulls h07 ok lib hth Gen.B32.good (by decide +kernel) h20
theorem n30 (h07 : Known) : ∀ k ∈ [30, 31, 32, 33, 34, 35, 36, 37, 38, 39], Gen.NoHull (Gen.hullAt Gen.B32.HL k) := no_hulls h07 ok lib hth Gen.B32.good (by decide +kernel) h30
theorem n40 (h07 : Known) : ∀ k ∈ [40, 41, 42, 43, 44, 45, 46, 47, 48, 49], Gen.NoHull (Gen.hullAt Gen.B32.HL k) := no_hulls h07 ok lib hth Gen.B32.good (by decide +kernel) h40
theorem n50 (h07 : Known) : ∀ k ∈ [50, 51, 52, 53, 54, 55, 56, 57, 58], Gen.NoHull (Gen.hullAt Gen.B32.HL k) := no_hulls h07 ok lib hth Gen.B32.good (by decide +kernel) h50
def L : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] ++ ([10, 11, 12, 13, 14, 15, 16, 17, 18, 19] ++ ([20, 21, 22, 23, 24, 25, 26, 27, 28, 29] ++ ([30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ++ ([40, 41, 42, 43, 44, 45, 46, 47, 48, 49] ++ ([50, 51, 52, 53, 54, 55, 56, 57, 58])))))
theorem all (h07 : Known) : ∀ k ∈ L, Gen.NoHull (Gen.hullAt Gen.B32.HL k) := (nh_app (n0 h07) (nh_app (n10 h07) (nh_app (n20 h07) (nh_app (n30 h07) (nh_app (n40 h07) (n50 h07))))))
end T28.HC1.PB32
#print axioms T28.HC1.PB32.all
