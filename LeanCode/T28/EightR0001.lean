import T28.EightR0001S
import T28.EightR0001W1
import T28.EightR0001W2
import T28.EightR0001F1
import T28.EightR0001F2
import T28.EightR0001F3
import T28.EightR0001F4
import T28.EightR0001F5
import T28.EightR0001F6
import T28.EightR0001F7
import T28.EightR0001F8
import T28.EightR0001F9
import T28.EightR0001F10
import T28.EightR0001F11
import T28.EightR0001F12
import T28.EightR0001F13
import T28.EightR0001F14
import T28.EightR0001F15
import T28.EightR0001F16
import T28.EightR0001F17
import T28.EightR0001F18
import T28.EightR0001F19

/-! # The certificate "r0001" -/
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T28.C8.R0001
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
theorem st_ok : StarsOK C 23 23 P8 6580480 P9 6580480 6450614 where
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
    have a : g h = 46038595 + 6450614 * (h - 9) := by simp only [g, show h ≠ 4 by omega, show h ≠ 5 by omega, show h ≠ 6 by omega, show h ≠ 7 by omega, show h ≠ 8 by omega, if_false]
    rw [a, show g 9 = 46038595 from rfl]
theorem low : ∀ h, 4 ≤ h → 13515360 + 6450614 * h ≤ g h + 4 * 6450614 := by
  intro h h4; unfold g; split_ifs <;> omega
theorem hi : ∀ h, 4 ≤ h → 9 ≤ h → 13515360 + 6450614 * h + 270165 ≤ g h + 4 * 6450614 := by
  intro h h4 h8; unfold g; split_ifs <;> omega
/-- every hull degree of a minimizer is below 9 -/
theorem top (h07 : Known) : ∀ Y, minimizes Y → ∀ (A : CaseGeometry.Faceted Y) (v : Fin 28), (A.atlas.nbr v).card < 9 :=
  card_lt (α := 13515360) (t := 6450614) (δ := 270165) ok st_ok low hi (by decide +kernel) h07
end T28.C8.R0001
#print axioms T28.C8.R0001.top
