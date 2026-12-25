import T28.EightR002S
import T28.EightR002W1
import T28.EightR002W2
import T28.EightR002F1
import T28.EightR002F2
import T28.EightR002F3
import T28.EightR002F4
import T28.EightR002F5
import T28.EightR002F6
import T28.EightR002F7
import T28.EightR002F8
import T28.EightR002F9
import T28.EightR002F10
import T28.EightR002F11
import T28.EightR002F12
import T28.EightR002F13
import T28.EightR002F14
import T28.EightR002F15
import T28.EightR002F16
import T28.EightR002F17
import T28.EightR002F18
import T28.EightR002F19

/-! # The certificate "r002 max8" -/
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T28.C8.R002
open T28.Cls T28.Face T28.Face.K

theorem ok : OK C where
  len := by decide
  side := ⟨by decide, sS, sL⟩
  out := outer_of ou
  lam := by decide +kernel
  vb := (vecs_sound ve).1
  vx := fun c hc o ho => (vecs_sound ve).2.1 c (by revert hc; revert c; decide) o (by revert ho; revert o; decide)
  edge := fun c hc o ho => (vecs_sound ve).2.2 c (by revert hc; revert c; decide) o (by revert ho; revert o; decide)
  symm := sy
  n := by decide
  Q := by decide +kernel
  full := full_of (by decide +kernel) co
  goodS := (goodS_add PS0 (goodS_add PS1 (goodS_add PS2 (goodS_add PS3 (goodS_add PS4 (goodS_add PS5 (goodS_add PS6 (goodS_add PS7 (goodS_add PS8 (goodS_add PS9 (goodS_add PS10 (goodS_add PS11 (goodS_add PS12 (goodS_add PS13 (goodS_add PS14 (goodS_add PS15 (goodS_add PS16 (goodS_add PS17 PS18))))))))))))))))))
  goodL := (goodL_add PL0 (goodL_add PL1 (goodL_add PL2 (goodL_add PL3 (goodL_add PL4 (goodL_add PL5 (goodL_add PL6 (goodL_add PL7 (goodL_add PL8 (goodL_add PL9 (goodL_add PL10 (goodL_add PL11 (goodL_add PL12 (goodL_add PL13 (goodL_add PL14 (goodL_add PL15 (goodL_add PL16 (goodL_add PL17 PL18))))))))))))))))))
  K := by decide +kernel
theorem st_ok : StarsOK C 23 23 P8 6580480 P9 6580480 0 where
  words := by
    intro h h4 h7; interval_cases h
    · exact s4
    · exact s5
    · exact s6
    · exact words_split s70 s71 s72 s73
  labs := by
    intro h h4 h7; interval_cases h
    · exact l4
    · exact l5
    · exact l6
    · exact l7
  pot8 := p8
  pot9 := p9
  q8 := by decide +kernel
  q9 := by decide +kernel
  v8 := by decide +kernel
  v9 := by decide +kernel
  k9 := by decide +kernel
  big := fun h hh => by
    show g h = g 9 + _ * (h - 9)
    have a : g h = 46038595 + 0 * (h - 9) := by simp only [g, show h ≠ 4 by omega, show h ≠ 5 by omega, show h ≠ 6 by omega, show h ≠ 7 by omega, show h ≠ 8 by omega, if_false]
    rw [a, show g 9 = 46038595 from rfl]
theorem top (h07 : Known) : Shut8 fun x y z => 0 ≤ x ∧ 0 ≤ y ∧ 2 ≤ z := by
  refine shut (G := 662537694) ok st_ok (by decide +kernel) ?_ h07
  intro a b c d e h1 h2 h3
  show 662537694 ≤ a * 13515360 + b * 19965975 + c * 26416588 + d * 32867203 + e * 39458115
  obtain ⟨h4, h5, h6⟩ := h3; omega
end T28.C8.R002
#print axioms T28.C8.R002.top
