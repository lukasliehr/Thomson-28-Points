import T28.EightI22S
import T28.EightI22W1
import T28.EightI22W2
import T28.EightI22F1
import T28.EightI22F2
import T28.EightI22F3
import T28.EightI22F4
import T28.EightI22F5
import T28.EightI22F6
import T28.EightI22F7
import T28.EightI22F8
import T28.EightI22F9
import T28.EightI22F10
import T28.EightI22F11
import T28.EightI22F12
import T28.EightI22F13
import T28.EightI22F14
import T28.EightI22F15
import T28.EightI22F16

/-! # The certificate "cap" -/
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T28.C8.I22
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
  full := fu
  goodS := (goodS_add PS0 (goodS_add PS1 (goodS_add PS2 (goodS_add PS3 (goodS_add PS4 (goodS_add PS5 (goodS_add PS6 (goodS_add PS7 (goodS_add PS8 (goodS_add PS9 (goodS_add PS10 (goodS_add PS11 (goodS_add PS12 (goodS_add PS13 (goodS_add PS14 PS15)))))))))))))))
  goodL := (goodL_add PL0 (goodL_add PL1 (goodL_add PL2 (goodL_add PL3 (goodL_add PL4 (goodL_add PL5 (goodL_add PL6 (goodL_add PL7 (goodL_add PL8 (goodL_add PL9 (goodL_add PL10 (goodL_add PL11 (goodL_add PL12 (goodL_add PL13 (goodL_add PL14 PL15)))))))))))))))
  K := by decide +kernel
def Kc : Nat → Nat := fun h => if h = 4 then 17040385 else if h = 5 then 17106178 else if h = 6 then 17171970 else if h = 8 then 526338 else 0
def nn : Nat → Nat := fun e => [2, 10, 15, 1].getD e 0
theorem st_ok : CapOK C [4, 5, 6, 8] nn Kc where
  z := rfl
  small := by decide
  room := by decide +kernel
  words := by
    intro h hh; simp only [List.mem_cons, List.not_mem_nil, or_false] at hh; rcases hh with rfl | rfl | rfl | rfl
    · exact s4
    · exact s5
    · exact s6
    · exact words_splitK (.inr s80) (.inr s81) (.inr s82) (.inl rfl)
  labs := by
    intro h hh; simp only [List.mem_cons, List.not_mem_nil, or_false] at hh; rcases hh with rfl | rfl | rfl | rfl
    · exact l4
    · exact l5
    · exact l6
    · exact l8
  big := by decide +kernel
/-- exactly one vertex of degree 8, all others at most 7, 2 <= n4 <= 2, 0 <= n7 <= 0 -/
theorem top (h07 : Known) : Shut8 fun x y z => (2 ≤ x ∧ x ≤ 2) ∧ (0 ≤ y ∧ y ≤ 0) ∧ z = 1 := by
  refine shut_cap (G := 663825364) ok st_ok (by decide +kernel) ?_ h07
  intro a b c d e h1 h2 h3
  obtain ⟨⟨h4, h5⟩, ⟨h6, h7⟩, h8⟩ := h3
  refine ⟨⟨.inl (by decide), .inl (by decide), .inl (by decide), .inr (by omega), .inl (by decide)⟩, ?_, ?_⟩
  · show a ≤ 2 ∧ b ≤ 10 ∧ c ≤ 15 ∧ d + e ≤ 1; omega
  · show 663825364 ≤ a * 13086881 + b * 19836250 + c * 26598796 + d * 0 + e * 40307162; omega
end T28.C8.I22
#print axioms T28.C8.I22.top
