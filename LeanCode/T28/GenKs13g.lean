import T28.GenKs13gS
import T28.GenNone9
import T28.GenCs13g
import T28.GenKs13gF1
import T28.GenKs13gF2
import T28.GenKs13gF3
import T28.GenKs13gF4
import T28.GenKs13gF5
import T28.GenKs13gF6
import T28.GenKs13gF7
import T28.GenKs13gF8
import T28.GenKs13gF9
import T28.GenKs13gF10
import T28.GenKs13gF11
import T28.GenKs13gF12
import T28.GenKs13gF13
import T28.GenKs13gF14
import T28.GenKs13gF15
import T28.GenKs13gF16
import T28.GenKs13gF17
import T28.GenKs13gF18
import T28.GenKs13gF19
import T28.GenKs13gF20
import T28.GenKs13gF21
import T28.GenKs13gF22
import T28.GenKs13gF23
import T28.GenKs13gF24
import T28.GenKs13gF25
import T28.GenKs13gF26
import T28.GenKs13gF27
import T28.GenKs13gF28
import T28.GenKs13gF29
import T28.GenKs13gF30
import T28.GenKs13gF31
import T28.GenKs13gF32
import T28.GenKs13gF33
import T28.GenKs13gF34
import T28.GenKs13gF35
import T28.GenKs13gF36

/-! # The class (1,3) is impossible -/
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T28.GenKs13g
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
  goodS := (goodS_add PS0 (goodS_add PS1 (goodS_add PS2 (goodS_add PS3 (goodS_add PS4 (goodS_add PS5 (goodS_add PS6 (goodS_add PS7 (goodS_add PS8 (goodS_add PS9 (goodS_add PS10 (goodS_add PS11 (goodS_add PS12 (goodS_add PS13 (goodS_add PS14 (goodS_add PS15 (goodS_add PS16 (goodS_add PS17 (goodS_add PS18 (goodS_add PS19 (goodS_add PS20 (goodS_add PS21 (goodS_add PS22 (goodS_add PS23 (goodS_add PS24 (goodS_add PS25 (goodS_add PS26 (goodS_add PS27 (goodS_add PS28 (goodS_add PS29 (goodS_add PS30 (goodS_add PS31 (goodS_add PS32 (goodS_add PS33 (goodS_add PS34 PS35)))))))))))))))))))))))))))))))))))
  goodL := (goodL_add PL0 (goodL_add PL1 (goodL_add PL2 (goodL_add PL3 (goodL_add PL4 (goodL_add PL5 (goodL_add PL6 (goodL_add PL7 (goodL_add PL8 (goodL_add PL9 (goodL_add PL10 (goodL_add PL11 (goodL_add PL12 (goodL_add PL13 (goodL_add PL14 (goodL_add PL15 (goodL_add PL16 (goodL_add PL17 (goodL_add PL18 (goodL_add PL19 (goodL_add PL20 (goodL_add PL21 (goodL_add PL22 (goodL_add PL23 (goodL_add PL24 (goodL_add PL25 (goodL_add PL26 (goodL_add PL27 (goodL_add PL28 (goodL_add PL29 (goodL_add PL30 (goodL_add PL31 (goodL_add PL32 (goodL_add PL33 (goodL_add PL34 PL35)))))))))))))))))))))))))))))))))))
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
/-- the certificate gives the table of the search -/
theorem slk : Gen.Slack C O nn Kh 1 3 Gen.Cs13g.CK.B Gen.Cs13g.CK.t where
  ok := ok
  W := wo
  hO := by decide
  n0 := rfl
  n1 := rfl
  n2 := rfl
  n3 := rfl
  u := by decide
  sl := by decide +kernel
  bud := by decide +kernel
/-- the hull is one of the list -/
theorem among (h07 : Known) : Gen.Among Gen.Cs13g.HH Gen.Cs13g.nH 1 3 :=
  GenW.search_scaled h07 Gen.Cs13g.search Gen.Cs13g.good slk Gen.Cs13g.scale rfl rfl (Gen.none9 h07) (by
    intro E hE; simp only [Gen.Cs13g.D, List.mem_cons, List.not_mem_nil, or_false] at hE)
end T28.GenKs13g
#print axioms T28.GenKs13g.among
