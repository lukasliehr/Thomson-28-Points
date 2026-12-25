import T28.GenKs12kS
import T28.GenNone9
import T28.GenCs12k
import T28.GenKs12kF1
import T28.GenKs12kF2
import T28.GenKs12kF3
import T28.GenKs12kF4
import T28.GenKs12kF5
import T28.GenKs12kF6
import T28.GenKs12kF7
import T28.GenKs12kF8
import T28.GenKs12kF9
import T28.GenKs12kF10
import T28.GenKs12kF11
import T28.GenKs12kF12
import T28.GenKs12kF13
import T28.GenKs12kF14
import T28.GenKs12kF15

/-! # The class (1,2) is impossible -/
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T28.GenKs12k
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
  goodS := (goodS_add PS0 (goodS_add PS1 (goodS_add PS2 (goodS_add PS3 (goodS_add PS4 (goodS_add PS5 (goodS_add PS6 (goodS_add PS7 (goodS_add PS8 (goodS_add PS9 (goodS_add PS10 (goodS_add PS11 (goodS_add PS12 (goodS_add PS13 PS14))))))))))))))
  goodL := (goodL_add PL0 (goodL_add PL1 (goodL_add PL2 (goodL_add PL3 (goodL_add PL4 (goodL_add PL5 (goodL_add PL6 (goodL_add PL7 (goodL_add PL8 (goodL_add PL9 (goodL_add PL10 (goodL_add PL11 (goodL_add PL12 (goodL_add PL13 PL14))))))))))))))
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
theorem slk : Gen.Slack C O nn Kh 1 2 Gen.Cs12k.CK.B Gen.Cs12k.CK.t where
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
theorem among (h07 : Known) : Gen.Among Gen.Cs12k.HH Gen.Cs12k.nH 1 2 :=
  GenW.search_scaled h07 Gen.Cs12k.search Gen.Cs12k.good slk Gen.Cs12k.scale rfl rfl (Gen.none9 h07) (by
    intro E hE; simp only [Gen.Cs12k.D, List.mem_cons, List.not_mem_nil, or_false] at hE)
end T28.GenKs12k
#print axioms T28.GenKs12k.among
