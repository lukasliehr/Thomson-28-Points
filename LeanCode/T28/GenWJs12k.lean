import T28.GenKs12k
import T28.HullCertPB12kX
import T28.GenWPart

/-! # The class with 1 vertices of degree 4 and 2 of degree 7: every hull that the search leaves is excluded (written by work/genw/split.py) -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace T28.GenW
open T28.Cls
theorem mir12_0 : mirA Gen.B12k.HL Gen.Cs12k.HH 0 100 = true := by decide +kernel
theorem mir12_1 : mirA Gen.B12k.HL Gen.Cs12k.HH 100 100 = true := by decide +kernel
theorem mir12_2 : mirA Gen.B12k.HL Gen.Cs12k.HH 200 100 = true := by decide +kernel
theorem mir12_3 : mirA Gen.B12k.HL Gen.Cs12k.HH 300 100 = true := by decide +kernel
theorem mir12_4 : mirA Gen.B12k.HL Gen.Cs12k.HH 400 100 = true := by decide +kernel
theorem mir12_5 : mirA Gen.B12k.HL Gen.Cs12k.HH 500 100 = true := by decide +kernel
theorem mir12_6 : mirA Gen.B12k.HL Gen.Cs12k.HH 600 100 = true := by decide +kernel
theorem mir12_7 : mirA Gen.B12k.HL Gen.Cs12k.HH 700 100 = true := by decide +kernel
theorem mir12_8 : mirA Gen.B12k.HL Gen.Cs12k.HH 800 86 = true := by decide +kernel
theorem mir12 : MirFrom Gen.B12k.HL Gen.Cs12k.HH Gen.Cs12k.nH 0 := mir_step mir12_0 (mir_step mir12_1 (mir_step mir12_2 (mir_step mir12_3 (mir_step mir12_4 (mir_step mir12_5 (mir_step mir12_6 (mir_step mir12_7 (mir_step mir12_8 (mir_end (by decide))))))))))
theorem all12 : Nat.beq (mask HC1.PB12kX.L) (Nat.sub (Nat.shiftLeft 1 Gen.Cs12k.nH) 1) = true := by decide +kernel
theorem done12 (h07 : Known) (FL : List ℕ) : Gen.Done FL fun x y => x = 1 ∧ y = 2 :=
  done_parts h07 (GenKs12k.among h07) mir12 all12 (HC1.PB12kX.all h07)
end T28.GenW
#print axioms T28.GenW.done12
