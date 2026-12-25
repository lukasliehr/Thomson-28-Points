import T28.GenKa43S
import T28.GenKa43F1
import T28.GenKa43F2
import T28.GenKa43F3
import T28.GenKa43F4
import T28.GenKa43F5
import T28.GenKa43F6
import T28.GenKa43F7
import T28.GenKa43F8
import T28.GenKa43F9
import T28.GenKa43F10
import T28.GenKa43F11
import T28.GenKa43F12
import T28.GenKa43F13
import T28.GenKa43F14
import T28.GenKa43F15
import T28.GenKa43F16
import T28.GenKa43F17
import T28.GenKa43F18
import T28.GenKa43F19
import T28.GenKa43F20
import T28.GenKa43F21
import T28.GenKa43F22
import T28.GenKa43F23
import T28.GenKa43F24
import T28.GenKa43F25
import T28.GenKa43F26
import T28.GenKa43F27
import T28.GenKa43F28
import T28.GenKa43F29
import T28.GenKa43F30
import T28.GenKa43F31
import T28.GenKa43F32
import T28.GenKa43F33
import T28.GenKa43F34

/-! # The class (4,3) is impossible -/
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T28.GenKa43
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
  goodS := (goodS_add PS0 (goodS_add PS1 (goodS_add PS2 (goodS_add PS3 (goodS_add PS4 (goodS_add PS5 (goodS_add PS6 (goodS_add PS7 (goodS_add PS8 (goodS_add PS9 (goodS_add PS10 (goodS_add PS11 (goodS_add PS12 (goodS_add PS13 (goodS_add PS14 (goodS_add PS15 (goodS_add PS16 (goodS_add PS17 (goodS_add PS18 (goodS_add PS19 (goodS_add PS20 (goodS_add PS21 (goodS_add PS22 (goodS_add PS23 (goodS_add PS24 (goodS_add PS25 (goodS_add PS26 (goodS_add PS27 (goodS_add PS28 (goodS_add PS29 (goodS_add PS30 (goodS_add PS31 (goodS_add PS32 PS33)))))))))))))))))))))))))))))))))
  goodL := (goodL_add PL0 (goodL_add PL1 (goodL_add PL2 (goodL_add PL3 (goodL_add PL4 (goodL_add PL5 (goodL_add PL6 (goodL_add PL7 (goodL_add PL8 (goodL_add PL9 (goodL_add PL10 (goodL_add PL11 (goodL_add PL12 (goodL_add PL13 (goodL_add PL14 (goodL_add PL15 (goodL_add PL16 (goodL_add PL17 (goodL_add PL18 (goodL_add PL19 (goodL_add PL20 (goodL_add PL21 (goodL_add PL22 (goodL_add PL23 (goodL_add PL24 (goodL_add PL25 (goodL_add PL26 (goodL_add PL27 (goodL_add PL28 (goodL_add PL29 (goodL_add PL30 (goodL_add PL31 (goodL_add PL32 PL33)))))))))))))))))))))))))))))))))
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
theorem shut (h07 : Known) : Shut fun x y => x = 4 ∧ y = 3 := by
  refine shut_of h07 (G := 158483920) ok wo (by decide) ?_ (by decide +kernel)
  intro x y n5 n6 h e5 e6
  have g4 : C.g 4 = 0 := rfl; have g5 : C.g 5 = 3576739 := rfl; have g6 : C.g 6 = 7209051 := rfl; have g7 : C.g 7 = 10840011 := rfl
  have n0 : nn 0 = 4 := rfl; have n1 : nn 1 = 7 := rfl; have n2 : nn 2 = 14 := rfl; have n3 : nn 3 = 3 := rfl
  rw [gain, g4, g5, g6, g7, n0, n1, n2, n3]
  push_cast; omega
end T28.GenKa43
#print axioms T28.GenKa43.shut
