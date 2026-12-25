import T28.GenKa42S
import T28.GenKa42F1
import T28.GenKa42F2
import T28.GenKa42F3
import T28.GenKa42F4
import T28.GenKa42F5
import T28.GenKa42F6
import T28.GenKa42F7
import T28.GenKa42F8
import T28.GenKa42F9
import T28.GenKa42F10
import T28.GenKa42F11
import T28.GenKa42F12
import T28.GenKa42F13
import T28.GenKa42F14
import T28.GenKa42F15
import T28.GenKa42F16
import T28.GenKa42F17
import T28.GenKa42F18

/-! # The class (4,2) is impossible -/
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T28.GenKa42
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
  full := fu
  goodS := (goodS_add PS0 (goodS_add PS1 (goodS_add PS2 (goodS_add PS3 (goodS_add PS4 (goodS_add PS5 (goodS_add PS6 (goodS_add PS7 (goodS_add PS8 (goodS_add PS9 (goodS_add PS10 (goodS_add PS11 (goodS_add PS12 (goodS_add PS13 (goodS_add PS14 (goodS_add PS15 (goodS_add PS16 PS17)))))))))))))))))
  goodL := (goodL_add PL0 (goodL_add PL1 (goodL_add PL2 (goodL_add PL3 (goodL_add PL4 (goodL_add PL5 (goodL_add PL6 (goodL_add PL7 (goodL_add PL8 (goodL_add PL9 (goodL_add PL10 (goodL_add PL11 (goodL_add PL12 (goodL_add PL13 (goodL_add PL14 (goodL_add PL15 (goodL_add PL16 PL17)))))))))))))))))
  K := by decide +kernel
  lab := by
    intro d hd; simp only [O, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact labs_sound l4
    · exact labs_sound l5
    · exact labs_sound l6
    · exact labs_sound l7
theorem wo : WordsOK nn O C.D C.Lb C.B C.V C.u Kh where
  room := by decide +kernel
  ok := by
    intro d hd; simp only [O, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact s4
    · exact s5
    · exact s6
    · exact s7
/-- minimizers with n4, n7 as in the statement do not exist -/
theorem shut (h07 : Known) : Shut fun x y => x = 4 ∧ y = 2 := by
  refine shut_of h07 (G := 159210914) ok wo (by decide) ?_ (by decide +kernel)
  intro x y n5 n6 h e5 e6
  have g4 : C.g 4 = 0 := rfl; have g5 : C.g 5 = 3589523 := rfl; have g6 : C.g 6 = 7244263 := rfl; have g7 : C.g 7 = 10882784 := rfl
  have n0 : nn 0 = 4 := rfl; have n1 : nn 1 = 6 := rfl; have n2 : nn 2 = 16 := rfl; have n3 : nn 3 = 2 := rfl
  rw [gain, g4, g5, g6, g7, n0, n1, n2, n3]
  push_cast; omega
end T28.GenKa42
#print axioms T28.GenKa42.shut
