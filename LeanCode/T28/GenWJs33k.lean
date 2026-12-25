import T28.GenKs33k
import T28.HullCertPB33kX
import T28.GenWPart

/-! # The class with 3 vertices of degree 4 and 3 of degree 7: every hull that the search leaves is excluded (written by work/genw/split.py) -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace T28.GenW
open T28.Cls
theorem mir33_0 : mirA Gen.B33k.HL Gen.Cs33k.HH 0 60 = true := by decide +kernel
theorem mir33 : MirFrom Gen.B33k.HL Gen.Cs33k.HH Gen.Cs33k.nH 0 := mir_step mir33_0 (mir_end (by decide))
theorem all33 : Nat.beq (mask HC1.PB33kX.L) (Nat.sub (Nat.shiftLeft 1 Gen.Cs33k.nH) 1) = true := by decide +kernel
theorem done33 (h07 : Known) (FL : List ℕ) : Gen.Done FL fun x y => x = 3 ∧ y = 3 :=
  done_parts h07 (GenKs33k.among h07) mir33 all33 (HC1.PB33kX.all h07)
end T28.GenW
#print axioms T28.GenW.done33
