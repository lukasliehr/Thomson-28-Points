import T28.HullCertNine
import T28.HullCertSeries9
import T28.HullCertCell9
import T28.HullCertNode9A
import T28.HullCertNode9B
import T28.HullCertNode9C
import T28.HullCertNode9D
import T28.HullCertNode9E
import T28.HullCertNode9F
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
/-! # No hull that passes the test with nine labels belongs to a minimizer -/
namespace T28.Nine
open T28.HC1 T28.HC9 T28.Hull27
theorem base : ∀ i < nB, Base C9 (typ B i) := by
  intro i hi
  have hi : i < 2730 := hi
  rcases Nat.lt_or_ge i 40 with h | h
  · exact base_of (C := C9) nodeS0 nodeL0 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 80 with h | h
  · exact base_of (C := C9) nodeS1 nodeL1 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 120 with h | h
  · exact base_of (C := C9) nodeS2 nodeL2 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 160 with h | h
  · exact base_of (C := C9) nodeS3 nodeL3 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 200 with h | h
  · exact base_of (C := C9) nodeS4 nodeL4 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 240 with h | h
  · exact base_of (C := C9) nodeS5 nodeL5 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 280 with h | h
  · exact base_of (C := C9) nodeS6 nodeL6 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 320 with h | h
  · exact base_of (C := C9) nodeS7 nodeL7 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 360 with h | h
  · exact base_of (C := C9) nodeS8 nodeL8 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 400 with h | h
  · exact base_of (C := C9) nodeS9 nodeL9 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 440 with h | h
  · exact base_of (C := C9) nodeS10 nodeL10 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 480 with h | h
  · exact base_of (C := C9) nodeS11 nodeL11 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 520 with h | h
  · exact base_of (C := C9) nodeS12 nodeL12 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 560 with h | h
  · exact base_of (C := C9) nodeS13 nodeL13 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 600 with h | h
  · exact base_of (C := C9) nodeS14 nodeL14 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 640 with h | h
  · exact base_of (C := C9) nodeS15 nodeL15 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 680 with h | h
  · exact base_of (C := C9) nodeS16 nodeL16 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 720 with h | h
  · exact base_of (C := C9) nodeS17 nodeL17 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 760 with h | h
  · exact base_of (C := C9) nodeS18 nodeL18 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 800 with h | h
  · exact base_of (C := C9) nodeS19 nodeL19 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 840 with h | h
  · exact base_of (C := C9) nodeS20 nodeL20 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 880 with h | h
  · exact base_of (C := C9) nodeS21 nodeL21 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 920 with h | h
  · exact base_of (C := C9) nodeS22 nodeL22 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 960 with h | h
  · exact base_of (C := C9) nodeS23 nodeL23 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 1000 with h | h
  · exact base_of (C := C9) nodeS24 nodeL24 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 1040 with h | h
  · exact base_of (C := C9) nodeS25 nodeL25 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 1080 with h | h
  · exact base_of (C := C9) nodeS26 nodeL26 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 1120 with h | h
  · exact base_of (C := C9) nodeS27 nodeL27 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 1160 with h | h
  · exact base_of (C := C9) nodeS28 nodeL28 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 1200 with h | h
  · exact base_of (C := C9) nodeS29 nodeL29 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 1240 with h | h
  · exact base_of (C := C9) nodeS30 nodeL30 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 1280 with h | h
  · exact base_of (C := C9) nodeS31 nodeL31 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 1320 with h | h
  · exact base_of (C := C9) nodeS32 nodeL32 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 1360 with h | h
  · exact base_of (C := C9) nodeS33 nodeL33 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 1400 with h | h
  · exact base_of (C := C9) nodeS34 nodeL34 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 1440 with h | h
  · exact base_of (C := C9) nodeS35 nodeL35 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 1480 with h | h
  · exact base_of (C := C9) nodeS36 nodeL36 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 1520 with h | h
  · exact base_of (C := C9) nodeS37 nodeL37 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 1560 with h | h
  · exact base_of (C := C9) nodeS38 nodeL38 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 1600 with h | h
  · exact base_of (C := C9) nodeS39 nodeL39 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 1640 with h | h
  · exact base_of (C := C9) nodeS40 nodeL40 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 1680 with h | h
  · exact base_of (C := C9) nodeS41 nodeL41 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 1720 with h | h
  · exact base_of (C := C9) nodeS42 nodeL42 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 1760 with h | h
  · exact base_of (C := C9) nodeS43 nodeL43 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 1800 with h | h
  · exact base_of (C := C9) nodeS44 nodeL44 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 1840 with h | h
  · exact base_of (C := C9) nodeS45 nodeL45 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 1880 with h | h
  · exact base_of (C := C9) nodeS46 nodeL46 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 1920 with h | h
  · exact base_of (C := C9) nodeS47 nodeL47 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 1960 with h | h
  · exact base_of (C := C9) nodeS48 nodeL48 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 2000 with h | h
  · exact base_of (C := C9) nodeS49 nodeL49 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 2040 with h | h
  · exact base_of (C := C9) nodeS50 nodeL50 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 2080 with h | h
  · exact base_of (C := C9) nodeS51 nodeL51 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 2120 with h | h
  · exact base_of (C := C9) nodeS52 nodeL52 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 2160 with h | h
  · exact base_of (C := C9) nodeS53 nodeL53 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 2200 with h | h
  · exact base_of (C := C9) nodeS54 nodeL54 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 2240 with h | h
  · exact base_of (C := C9) nodeS55 nodeL55 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 2280 with h | h
  · exact base_of (C := C9) nodeS56 nodeL56 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 2320 with h | h
  · exact base_of (C := C9) nodeS57 nodeL57 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 2360 with h | h
  · exact base_of (C := C9) nodeS58 nodeL58 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 2400 with h | h
  · exact base_of (C := C9) nodeS59 nodeL59 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 2440 with h | h
  · exact base_of (C := C9) nodeS60 nodeL60 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 2480 with h | h
  · exact base_of (C := C9) nodeS61 nodeL61 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 2520 with h | h
  · exact base_of (C := C9) nodeS62 nodeL62 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 2560 with h | h
  · exact base_of (C := C9) nodeS63 nodeL63 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 2600 with h | h
  · exact base_of (C := C9) nodeS64 nodeL64 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 2640 with h | h
  · exact base_of (C := C9) nodeS65 nodeL65 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 2680 with h | h
  · exact base_of (C := C9) nodeS66 nodeL66 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 2720 with h | h
  · exact base_of (C := C9) nodeS67 nodeL67 i (by omega) (by omega)
  exact base_of (C := C9) nodeS68 nodeL68 i (by omega) (by omega)
theorem ent : ∀ i < n, Ent C9 DT h0 (entry P i) := by
  intro i hi
  have hi : i < 14990 := hi
  rcases Nat.lt_or_ge i 500 with h | h
  · exact cells_sound (C := C9) base cells0 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 1000 with h | h
  · exact cells_sound (C := C9) base cells1 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 1500 with h | h
  · exact cells_sound (C := C9) base cells2 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 2000 with h | h
  · exact cells_sound (C := C9) base cells3 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 2500 with h | h
  · exact cells_sound (C := C9) base cells4 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 3000 with h | h
  · exact cells_sound (C := C9) base cells5 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 3500 with h | h
  · exact cells_sound (C := C9) base cells6 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 4000 with h | h
  · exact cells_sound (C := C9) base cells7 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 4500 with h | h
  · exact cells_sound (C := C9) base cells8 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 5000 with h | h
  · exact cells_sound (C := C9) base cells9 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 5500 with h | h
  · exact cells_sound (C := C9) base cells10 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 6000 with h | h
  · exact cells_sound (C := C9) base cells11 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 6500 with h | h
  · exact cells_sound (C := C9) base cells12 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 7000 with h | h
  · exact cells_sound (C := C9) base cells13 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 7500 with h | h
  · exact cells_sound (C := C9) base cells14 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 8000 with h | h
  · exact cells_sound (C := C9) base cells15 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 8500 with h | h
  · exact cells_sound (C := C9) base cells16 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 9000 with h | h
  · exact cells_sound (C := C9) base cells17 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 9500 with h | h
  · exact cells_sound (C := C9) base cells18 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 10000 with h | h
  · exact cells_sound (C := C9) base cells19 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 10500 with h | h
  · exact cells_sound (C := C9) base cells20 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 11000 with h | h
  · exact cells_sound (C := C9) base cells21 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 11500 with h | h
  · exact cells_sound (C := C9) base cells22 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 12000 with h | h
  · exact cells_sound (C := C9) base cells23 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 12500 with h | h
  · exact cells_sound (C := C9) base cells24 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 13000 with h | h
  · exact cells_sound (C := C9) base cells25 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 13500 with h | h
  · exact cells_sound (C := C9) base cells26 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 14000 with h | h
  · exact cells_sound (C := C9) base cells27 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 14500 with h | h
  · exact cells_sound (C := C9) base cells28 i (by omega) (by omega)
  exact cells_sound (C := C9) base cells29 i (by omega) (by omega)
theorem small : ∀ r ≤ 8, ww dl r < 599187 := by decide +kernel
theorem wts : ∀ r ≤ 8, Cls.wt C9.T.d (16 * r) = ww dl r := by decide +kernel
theorem const : 2 ^ 26 * 1244983086 + 64 * 6283186 * (28 * m) + 28000000 * Face.K.sum H ≤ 64 * (th + 52000000 * h0) + 784000000 * H.getD 0 0 := by decide +kernel
end T28.Nine
namespace T28.HC9
open T28.Hull27 CaseGeometry
/-- **A hull that passes the test `T28.HC9.test` is not the hull of a minimizer, and neither is its mirror image.** -/
theorem hull9_none (h07 : Known) {Y : Config} (hY : minimizes Y) (A : Faceted Y) {F D : ℕ} (h : test F D = true) (g : T28.Gen.darts 52 F 0 = true) :
    ¬ T28.Gen.Fit A.atlas F ∧ ¬ T28.Gen.Fit (T28.Gen.flip A.atlas) F := by
  have key {T : Atlas} (hT : T = A.atlas ∨ T = T28.Gen.flip A.atlas) := nine_none h07 hY A Nine.ok (n := Nine.n) (by decide +kernel) Nine.small Nine.ent Nine.wts (thr_of Nine.const) h g hT
  exact ⟨key (.inl rfl), key (.inr rfl)⟩
end T28.HC9
#print axioms T28.HC9.hull9_none
