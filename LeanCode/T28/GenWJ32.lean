import T28.GenKs32g
import T28.HullCertPB32
import T28.GenWPart

/-! # The class with 3 vertices of degree 4 and 2 of degree 7: every hull that the search leaves is excluded (written by work/genw/split.py) -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace T28.GenW
open T28.Cls
theorem mir32_0 : mirA Gen.B32.HL Gen.Cs32g.HH 0 59 = true := by decide +kernel
theorem mir32 : MirFrom Gen.B32.HL Gen.Cs32g.HH Gen.Cs32g.nH 0 := mir_step mir32_0 (mir_end (by decide))
theorem all32 : Nat.beq (mask HC1.PB32.L) (Nat.sub (Nat.shiftLeft 1 Gen.Cs32g.nH) 1) = true := by decide +kernel
theorem done32 (h07 : Known) (FL : List ℕ) : Gen.Done FL fun x y => x = 3 ∧ y = 2 :=
  done_parts h07 (GenKs32g.among h07) mir32 all32 (HC1.PB32.all h07)
end T28.GenW
#print axioms T28.GenW.done32
