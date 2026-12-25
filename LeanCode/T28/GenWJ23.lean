import T28.GenKs23g
import T28.HullCertPB23
import T28.GenWPart

/-! # The class with 2 vertices of degree 4 and 3 of degree 7: every hull that the search leaves is excluded (written by work/genw/split.py) -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace T28.GenW
open T28.Cls
theorem mir23_0 : mirA Gen.B23.HL Gen.Cs23g.HH 0 100 = true := by decide +kernel
theorem mir23_1 : mirA Gen.B23.HL Gen.Cs23g.HH 100 100 = true := by decide +kernel
theorem mir23_2 : mirA Gen.B23.HL Gen.Cs23g.HH 200 45 = true := by decide +kernel
theorem mir23 : MirFrom Gen.B23.HL Gen.Cs23g.HH Gen.Cs23g.nH 0 := mir_step mir23_0 (mir_step mir23_1 (mir_step mir23_2 (mir_end (by decide))))
theorem all23 : Nat.beq (mask HC1.PB23.L) (Nat.sub (Nat.shiftLeft 1 Gen.Cs23g.nH) 1) = true := by decide +kernel
theorem done23 (h07 : Known) (FL : List ℕ) : Gen.Done FL fun x y => x = 2 ∧ y = 3 :=
  done_parts h07 (GenKs23g.among h07) mir23 all23 (HC1.PB23.all h07)
end T28.GenW
#print axioms T28.GenW.done23
