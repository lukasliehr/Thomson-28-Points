import T28.GenKs13g
import T28.HullCertPB13
import T28.GenWPart

/-! # The class with 1 vertices of degree 4 and 3 of degree 7: every hull that the search leaves is excluded (written by work/genw/split.py) -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace T28.GenW
open T28.Cls
theorem mir13_0 : mirA Gen.B13.HL Gen.Cs13g.HH 0 40 = true := by decide +kernel
theorem mir13 : MirFrom Gen.B13.HL Gen.Cs13g.HH Gen.Cs13g.nH 0 := mir_step mir13_0 (mir_end (by decide))
theorem all13 : Nat.beq (mask HC1.PB13.L) (Nat.sub (Nat.shiftLeft 1 Gen.Cs13g.nH) 1) = true := by decide +kernel
theorem done13 (h07 : Known) (FL : List ℕ) : Gen.Done FL fun x y => x = 1 ∧ y = 3 :=
  done_parts h07 (GenKs13g.among h07) mir13 all13 (HC1.PB13.all h07)
end T28.GenW
#print axioms T28.GenW.done13
