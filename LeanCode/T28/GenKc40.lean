import T28.GenKc40S
import T28.GenKc40F1
import T28.GenKc40F2

/-! # The class (4,0) is impossible -/
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T28.GenKc40
open T28.Cls T28.Face T28.Face.K

theorem ok : C.OK O where
  small := by decide
  len := by decide
  side := ⟨by decide, sS, sL⟩
  out := outer_of ou
  lam := by decide +kernel
  vb := (vecs_sound ve).1
  vx := (vecs_sound ve).2.1
  edge := (vecs_sound ve).2.2
  symm := sy
  n := by decide
  Q := by decide +kernel
  full := full_of (by decide +kernel) co
  goodS := (goodS_add PS0 PS1)
  goodL := (goodL_add PL0 PL1)
  K := by decide +kernel
  lab := by
    intro d hd; simp only [O, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact labs_sound l4
    · exact labs_sound l5
    · exact labs_sound l6
theorem wo : WordsOK nn O C.D C.Lb C.B C.V C.u Kh where
  room := by decide +kernel
  ok := by
    intro d hd; simp only [O, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact s4
    · exact s5
    · exact s6
/-- minimizers with n4, n7 as in the statement do not exist -/
theorem shut (h07 : Known) : Shut fun x y => x = 4 ∧ y = 0 := by
  refine shut_of h07 (G := 163017516) ok wo (by decide) ?_ (by decide +kernel)
  intro x y n5 n6 h e5 e6
  have g4 : C.g 4 = 1 := rfl; have g5 : C.g 5 = 3665658 := rfl; have g6 : C.g 6 = 7417744 := rfl; have g7 : C.g 7 = 0 := rfl
  have n0 : nn 0 = 4 := rfl; have n1 : nn 1 = 4 := rfl; have n2 : nn 2 = 20 := rfl; have n3 : nn 3 = 0 := rfl
  rw [gain, g4, g5, g6, g7, n0, n1, n2, n3]
  push_cast; omega
end T28.GenKc40
#print axioms T28.GenKc40.shut
