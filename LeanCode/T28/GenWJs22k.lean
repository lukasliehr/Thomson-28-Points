import T28.GenKs22k
import T28.HullCertPB22kX
import T28.GenWPart

/-! # The class with 2 vertices of degree 4 and 2 of degree 7: every hull that the search leaves is excluded (written by work/genw/split.py) -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace T28.GenW
open T28.Cls
theorem mir22_0 : mirA Gen.B22k.HL Gen.Cs22k.HH 0 100 = true := by decide +kernel
theorem mir22_1 : mirA Gen.B22k.HL Gen.Cs22k.HH 100 100 = true := by decide +kernel
theorem mir22_2 : mirA Gen.B22k.HL Gen.Cs22k.HH 200 100 = true := by decide +kernel
theorem mir22_3 : mirA Gen.B22k.HL Gen.Cs22k.HH 300 100 = true := by decide +kernel
theorem mir22_4 : mirA Gen.B22k.HL Gen.Cs22k.HH 400 100 = true := by decide +kernel
theorem mir22_5 : mirA Gen.B22k.HL Gen.Cs22k.HH 500 100 = true := by decide +kernel
theorem mir22_6 : mirA Gen.B22k.HL Gen.Cs22k.HH 600 100 = true := by decide +kernel
theorem mir22_7 : mirA Gen.B22k.HL Gen.Cs22k.HH 700 100 = true := by decide +kernel
theorem mir22_8 : mirA Gen.B22k.HL Gen.Cs22k.HH 800 100 = true := by decide +kernel
theorem mir22_9 : mirA Gen.B22k.HL Gen.Cs22k.HH 900 100 = true := by decide +kernel
theorem mir22_10 : mirA Gen.B22k.HL Gen.Cs22k.HH 1000 26 = true := by decide +kernel
theorem mir22 : MirFrom Gen.B22k.HL Gen.Cs22k.HH Gen.Cs22k.nH 0 := mir_step mir22_0 (mir_step mir22_1 (mir_step mir22_2 (mir_step mir22_3 (mir_step mir22_4 (mir_step mir22_5 (mir_step mir22_6 (mir_step mir22_7 (mir_step mir22_8 (mir_step mir22_9 (mir_step mir22_10 (mir_end (by decide))))))))))))
theorem all22 : Nat.beq (mask HC1.PB22kX.L) (Nat.sub (Nat.shiftLeft 1 Gen.Cs22k.nH) 1) = true := by decide +kernel
theorem done22 (h07 : Known) (FL : List ℕ) : Gen.Done FL fun x y => x = 2 ∧ y = 2 :=
  done_parts h07 (GenKs22k.among h07) mir22 all22 (HC1.PB22kX.all h07)
end T28.GenW
#print axioms T28.GenW.done22
