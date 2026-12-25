import T28.HullCertPB23S
import T28.HullCertPFree
import T28.HullCertPB23F1
import T28.HullCertPB23F2
import T28.HullCertPB23F3
import T28.HullCertPB23H1
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T28.HC1.PB23
open T28.Cls T28.HC1 T28.Face T28.Face.K

theorem lib : LibOK C P 2966 := lib_ok (fun i h => (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join N0 N40) N80) N120) N160) N200) N240) N280) N320) N360) N400) N440) N480) N520) N560) N600) N640) N680) N720) N760) N800) N840) i (Nat.zero_le _) h) ord
theorem n0 (h07 : Known) : ∀ k ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], Gen.NoHull (Gen.hullAt Gen.B23.HL k) := no_hulls h07 ok lib hth Gen.B23.good (by decide +kernel) h0
theorem n10 (h07 : Known) : ∀ k ∈ [10, 11, 12, 13, 14, 15, 16, 17, 18, 19], Gen.NoHull (Gen.hullAt Gen.B23.HL k) := no_hulls h07 ok lib hth Gen.B23.good (by decide +kernel) h10
theorem n20 (h07 : Known) : ∀ k ∈ [20, 21, 22, 23, 24, 25, 26, 27, 28, 29], Gen.NoHull (Gen.hullAt Gen.B23.HL k) := no_hulls h07 ok lib hth Gen.B23.good (by decide +kernel) h20
theorem n30 (h07 : Known) : ∀ k ∈ [30, 31, 32, 33, 34, 35, 36, 37, 38, 39], Gen.NoHull (Gen.hullAt Gen.B23.HL k) := no_hulls h07 ok lib hth Gen.B23.good (by decide +kernel) h30
theorem n40 (h07 : Known) : ∀ k ∈ [40, 41, 42, 43, 44, 45, 46, 47, 48, 49], Gen.NoHull (Gen.hullAt Gen.B23.HL k) := no_hulls h07 ok lib hth Gen.B23.good (by decide +kernel) h40
theorem n50 (h07 : Known) : ∀ k ∈ [50, 51, 52, 53, 54, 55, 56, 57, 58, 59], Gen.NoHull (Gen.hullAt Gen.B23.HL k) := no_hulls h07 ok lib hth Gen.B23.good (by decide +kernel) h50
theorem n60 (h07 : Known) : ∀ k ∈ [60, 61, 62, 63, 64, 65, 66, 67, 68, 69], Gen.NoHull (Gen.hullAt Gen.B23.HL k) := no_hulls h07 ok lib hth Gen.B23.good (by decide +kernel) h60
theorem n70 (h07 : Known) : ∀ k ∈ [70, 71, 72, 73, 74, 75, 76, 77, 78, 79], Gen.NoHull (Gen.hullAt Gen.B23.HL k) := no_hulls h07 ok lib hth Gen.B23.good (by decide +kernel) h70
theorem n80 (h07 : Known) : ∀ k ∈ [80, 81, 82, 83, 84, 85, 86, 87, 88, 89], Gen.NoHull (Gen.hullAt Gen.B23.HL k) := no_hulls h07 ok lib hth Gen.B23.good (by decide +kernel) h80
theorem n90 (h07 : Known) : ∀ k ∈ [90, 91, 92, 93, 94, 95, 96, 97, 98, 99], Gen.NoHull (Gen.hullAt Gen.B23.HL k) := no_hulls h07 ok lib hth Gen.B23.good (by decide +kernel) h90
theorem n100 (h07 : Known) : ∀ k ∈ [100, 101, 102, 103, 104, 105, 106, 107, 108, 109], Gen.NoHull (Gen.hullAt Gen.B23.HL k) := no_hulls h07 ok lib hth Gen.B23.good (by decide +kernel) h100
theorem n110 (h07 : Known) : ∀ k ∈ [110, 111, 112, 113, 114, 115, 116, 117, 118, 119], Gen.NoHull (Gen.hullAt Gen.B23.HL k) := no_hulls h07 ok lib hth Gen.B23.good (by decide +kernel) h110
theorem n120 (h07 : Known) : ∀ k ∈ [120, 121, 122, 123, 124, 125, 126, 127, 128, 129], Gen.NoHull (Gen.hullAt Gen.B23.HL k) := no_hulls h07 ok lib hth Gen.B23.good (by decide +kernel) h120
theorem n130 (h07 : Known) : ∀ k ∈ [130, 131, 132, 133, 134, 135, 136, 137, 138, 139], Gen.NoHull (Gen.hullAt Gen.B23.HL k) := no_hulls h07 ok lib hth Gen.B23.good (by decide +kernel) h130
theorem n140 (h07 : Known) : ∀ k ∈ [140, 141, 142, 143, 144, 145, 146, 147, 148, 149], Gen.NoHull (Gen.hullAt Gen.B23.HL k) := no_hulls h07 ok lib hth Gen.B23.good (by decide +kernel) h140
theorem n150 (h07 : Known) : ∀ k ∈ [150, 151, 152, 153, 154, 155, 156, 157, 158, 159], Gen.NoHull (Gen.hullAt Gen.B23.HL k) := no_hulls h07 ok lib hth Gen.B23.good (by decide +kernel) h150
theorem n160 (h07 : Known) : ∀ k ∈ [160, 161, 162, 163, 164, 165, 166, 167, 168, 169], Gen.NoHull (Gen.hullAt Gen.B23.HL k) := no_hulls h07 ok lib hth Gen.B23.good (by decide +kernel) h160
theorem n170 (h07 : Known) : ∀ k ∈ [170, 171, 172, 173, 174, 175, 176, 177, 178, 179], Gen.NoHull (Gen.hullAt Gen.B23.HL k) := no_hulls h07 ok lib hth Gen.B23.good (by decide +kernel) h170
theorem n180 (h07 : Known) : ∀ k ∈ [180, 181, 182, 183, 184, 185, 186, 187, 188, 189], Gen.NoHull (Gen.hullAt Gen.B23.HL k) := no_hulls h07 ok lib hth Gen.B23.good (by decide +kernel) h180
theorem n190 (h07 : Known) : ∀ k ∈ [190, 191, 192, 193, 194, 195, 196, 197, 198, 199], Gen.NoHull (Gen.hullAt Gen.B23.HL k) := no_hulls h07 ok lib hth Gen.B23.good (by decide +kernel) h190
theorem n200 (h07 : Known) : ∀ k ∈ [200, 201, 202, 203, 204, 205, 206, 207, 208, 209], Gen.NoHull (Gen.hullAt Gen.B23.HL k) := no_hulls h07 ok lib hth Gen.B23.good (by decide +kernel) h200
theorem n210 (h07 : Known) : ∀ k ∈ [210, 211, 212, 213, 214, 215, 216, 217, 218, 219], Gen.NoHull (Gen.hullAt Gen.B23.HL k) := no_hulls h07 ok lib hth Gen.B23.good (by decide +kernel) h210
theorem n220 (h07 : Known) : ∀ k ∈ [220, 221, 222, 223, 224, 225, 226, 227, 228, 229], Gen.NoHull (Gen.hullAt Gen.B23.HL k) := no_hulls h07 ok lib hth Gen.B23.good (by decide +kernel) h220
theorem n230 (h07 : Known) : ∀ k ∈ [230, 231, 232, 233, 234, 235, 236, 237, 238, 239], Gen.NoHull (Gen.hullAt Gen.B23.HL k) := no_hulls h07 ok lib hth Gen.B23.good (by decide +kernel) h230
theorem n240 (h07 : Known) : ∀ k ∈ [240, 241, 242, 243, 244], Gen.NoHull (Gen.hullAt Gen.B23.HL k) := no_hulls h07 ok lib hth Gen.B23.good (by decide +kernel) h240
def L : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] ++ ([10, 11, 12, 13, 14, 15, 16, 17, 18, 19] ++ ([20, 21, 22, 23, 24, 25, 26, 27, 28, 29] ++ ([30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ++ ([40, 41, 42, 43, 44, 45, 46, 47, 48, 49] ++ ([50, 51, 52, 53, 54, 55, 56, 57, 58, 59] ++ ([60, 61, 62, 63, 64, 65, 66, 67, 68, 69] ++ ([70, 71, 72, 73, 74, 75, 76, 77, 78, 79] ++ ([80, 81, 82, 83, 84, 85, 86, 87, 88, 89] ++ ([90, 91, 92, 93, 94, 95, 96, 97, 98, 99] ++ ([100, 101, 102, 103, 104, 105, 106, 107, 108, 109] ++ ([110, 111, 112, 113, 114, 115, 116, 117, 118, 119] ++ ([120, 121, 122, 123, 124, 125, 126, 127, 128, 129] ++ ([130, 131, 132, 133, 134, 135, 136, 137, 138, 139] ++ ([140, 141, 142, 143, 144, 145, 146, 147, 148, 149] ++ ([150, 151, 152, 153, 154, 155, 156, 157, 158, 159] ++ ([160, 161, 162, 163, 164, 165, 166, 167, 168, 169] ++ ([170, 171, 172, 173, 174, 175, 176, 177, 178, 179] ++ ([180, 181, 182, 183, 184, 185, 186, 187, 188, 189] ++ ([190, 191, 192, 193, 194, 195, 196, 197, 198, 199] ++ ([200, 201, 202, 203, 204, 205, 206, 207, 208, 209] ++ ([210, 211, 212, 213, 214, 215, 216, 217, 218, 219] ++ ([220, 221, 222, 223, 224, 225, 226, 227, 228, 229] ++ ([230, 231, 232, 233, 234, 235, 236, 237, 238, 239] ++ ([240, 241, 242, 243, 244]))))))))))))))))))))))))
theorem all (h07 : Known) : ∀ k ∈ L, Gen.NoHull (Gen.hullAt Gen.B23.HL k) := (nh_app (n0 h07) (nh_app (n10 h07) (nh_app (n20 h07) (nh_app (n30 h07) (nh_app (n40 h07) (nh_app (n50 h07) (nh_app (n60 h07) (nh_app (n70 h07) (nh_app (n80 h07) (nh_app (n90 h07) (nh_app (n100 h07) (nh_app (n110 h07) (nh_app (n120 h07) (nh_app (n130 h07) (nh_app (n140 h07) (nh_app (n150 h07) (nh_app (n160 h07) (nh_app (n170 h07) (nh_app (n180 h07) (nh_app (n190 h07) (nh_app (n200 h07) (nh_app (n210 h07) (nh_app (n220 h07) (nh_app (n230 h07) (n240 h07)))))))))))))))))))))))))
end T28.HC1.PB23
#print axioms T28.HC1.PB23.all
