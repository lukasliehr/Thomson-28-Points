import T28.GenKs33kS
import T28.GenNone9
import T28.GenCs33k
import T28.GenKs33kF1
import T28.GenKs33kF2
import T28.GenKs33kF3
import T28.GenKs33kF4
import T28.GenKs33kF5
import T28.GenKs33kF6
import T28.GenKs33kF7
import T28.GenKs33kF8
import T28.GenKs33kF9
import T28.GenKs33kF10
import T28.GenKs33kF11
import T28.GenKs33kF12
import T28.GenKs33kF13
import T28.GenKs33kF14
import T28.GenKs33kF15
import T28.GenKs33kF16
import T28.GenKs33kF17
import T28.GenKs33kF18
import T28.GenKs33kF19
import T28.GenKs33kF20
import T28.GenKs33kF21
import T28.GenKs33kF22
import T28.GenKs33kF23
import T28.GenKs33kF24
import T28.GenKs33kF25
import T28.GenKs33kF26
import T28.GenKs33kF27
import T28.GenKs33kF28
import T28.GenKs33kF29
import T28.GenKs33kF30

/-! # The class (3,3) is impossible -/
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T28.GenKs33k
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
  goodS := (goodS_add PS0 (goodS_add PS1 (goodS_add PS2 (goodS_add PS3 (goodS_add PS4 (goodS_add PS5 (goodS_add PS6 (goodS_add PS7 (goodS_add PS8 (goodS_add PS9 (goodS_add PS10 (goodS_add PS11 (goodS_add PS12 (goodS_add PS13 (goodS_add PS14 (goodS_add PS15 (goodS_add PS16 (goodS_add PS17 (goodS_add PS18 (goodS_add PS19 (goodS_add PS20 (goodS_add PS21 (goodS_add PS22 (goodS_add PS23 (goodS_add PS24 (goodS_add PS25 (goodS_add PS26 (goodS_add PS27 (goodS_add PS28 PS29)))))))))))))))))))))))))))))
  goodL := (goodL_add PL0 (goodL_add PL1 (goodL_add PL2 (goodL_add PL3 (goodL_add PL4 (goodL_add PL5 (goodL_add PL6 (goodL_add PL7 (goodL_add PL8 (goodL_add PL9 (goodL_add PL10 (goodL_add PL11 (goodL_add PL12 (goodL_add PL13 (goodL_add PL14 (goodL_add PL15 (goodL_add PL16 (goodL_add PL17 (goodL_add PL18 (goodL_add PL19 (goodL_add PL20 (goodL_add PL21 (goodL_add PL22 (goodL_add PL23 (goodL_add PL24 (goodL_add PL25 (goodL_add PL26 (goodL_add PL27 (goodL_add PL28 PL29)))))))))))))))))))))))))))))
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
theorem slk : Gen.Slack C O nn Kh 3 3 Gen.Cs33k.CK.B Gen.Cs33k.CK.t where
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
theorem among (h07 : Known) : Gen.Among Gen.Cs33k.HH Gen.Cs33k.nH 3 3 :=
  GenW.search_scaled h07 Gen.Cs33k.search Gen.Cs33k.good slk Gen.Cs33k.scale rfl rfl (Gen.none9 h07) (by
    intro E hE; simp only [Gen.Cs33k.D, List.mem_cons, List.not_mem_nil, or_false] at hE)
end T28.GenKs33k
#print axioms T28.GenKs33k.among
