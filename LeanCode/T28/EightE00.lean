import T28.EightE00S
import T28.EightE00W1
import T28.EightE00F1
import T28.EightE00F2
import T28.EightE00F3

/-! # The certificate "cap" -/
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T28.C8.E00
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
  goodS := (goodS_add PS0 (goodS_add PS1 PS2))
  goodL := (goodL_add PL0 (goodL_add PL1 PL2))
  K := by decide +kernel
def Kc : Nat → Nat := fun h => if h = 5 then 17106176 else if h = 6 then 17171968 else if h = 8 then 526336 else 0
def nn : Nat → Nat := fun e => [0, 14, 13, 1].getD e 0
theorem st_ok : CapOK C [5, 6, 8] nn Kc where
  z := rfl
  small := by decide
  room := by decide +kernel
  words := by
    intro h hh; simp only [List.mem_cons, List.not_mem_nil, or_false] at hh; rcases hh with rfl | rfl | rfl
    · exact s5
    · exact s6
    · exact words_splitK (.inl rfl) (.inr s81) (.inr s82) (.inl rfl)
  labs := by
    intro h hh; simp only [List.mem_cons, List.not_mem_nil, or_false] at hh; rcases hh with rfl | rfl | rfl
    · exact l5
    · exact l6
    · exact l8
  big := by decide +kernel
/-- exactly one vertex of degree 8, all others at most 7, 0 <= n4 <= 0, 0 <= n7 <= 0 -/
theorem top (h07 : Known) : Shut8 fun x y z => (0 ≤ x ∧ x ≤ 0) ∧ (0 ≤ y ∧ y ≤ 0) ∧ z = 1 := by
  refine shut_cap (G := 663361069) ok st_ok (by decide +kernel) ?_ h07
  intro a b c d e h1 h2 h3
  obtain ⟨⟨h4, h5⟩, ⟨h6, h7⟩, h8⟩ := h3
  refine ⟨⟨.inr (by omega), .inl (by decide), .inl (by decide), .inr (by omega), .inl (by decide)⟩, ?_, ?_⟩
  · show a ≤ 0 ∧ b ≤ 14 ∧ c ≤ 13 ∧ d + e ≤ 1; omega
  · show 663361069 ≤ a * 0 + b * 19870308 + c * 26544081 + d * 0 + e * 40103704; omega
end T28.C8.E00
#print axioms T28.C8.E00.top
