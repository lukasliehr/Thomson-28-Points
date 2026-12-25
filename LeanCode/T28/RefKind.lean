import T28.RefCertP4
import T28.RefSlot

/-! The kinds of the classes of pairs, and the scalar inequalities of all pairs from those of the classes. -/

namespace T28.Ref.Cert
open Finset CaseGeometry

theorem chord_all : ∀ i j : Fin 28, i < j → chordOk i j = true := by decide +kernel

/-- The kind of a class: 0 the longest edges, 1 the other edges, 2 pairs with a common neighbour, 3 other pairs. -/
def kind (c : ℕ) : ℕ := ([3, 2, 3, 2, 0, 1, 3, 2, 3, 3, 3, 2, 3, 3, 2, 1, 2, 3, 2, 2, 1, 3, 3, 1, 3, 3, 2, 1, 3, 1, 3, 2, 3, 2, 3] : List ℕ).getD c 0

theorem kind_lt : ∀ i j : Fin 28, i < j → cls i j < 35 := by decide +kernel
theorem kind_ok : ∀ i j : Fin 28, i < j → kind (cls i j) =
    cond (adjacent refRow i j) (cond (adjacent longRow i j) 0 1) (cond (lonely i j) 3 2) := by decide +kernel

/-- The chord interval of a kind, in units of `10 ^ (-4)`. -/
def kLo (k : ℕ) : ℕ := ([5620, 5620, 9000, 11200] : List ℕ).getD k 0
def kHi (c k : ℕ) : ℕ := ([c, 9000, 20000, 20000] : List ℕ).getD k 0

/-- The scalar inequalities of the classes, for the table `T` of the coefficients. -/
def ClassOk (T g : ℕ) (R2 : ℝ) (c : ℕ) : Prop := ∀ k < 35, ∀ s : ℝ, (sN k : ℝ) < 2 ^ 20 * s → 2 ^ 20 * s < sN k + 2 →
  SlotOK (g / 100) R2 (fun j => wt (CAP.slot 484 T k) j) s ((kLo (kind k) : ℕ) / 10000) ((kHi c (kind k) : ℕ) / 10000)

/-- **The scalar inequalities** of all pairs. -/
theorem slots_all {D : Dat} {g c : ℕ} {R2 : ℝ} {a₁ b₁ c₁ d₁ : ℝ} (h : Critical a₁ b₁ c₁ d₁) (ok : ClassOk D.b g R2 c) {i j : Fin 28}
    (hij : i < j) : SlotOK (g / 100) R2 (wf D i j) (chord (conf a₁ b₁ c₁ d₁) i j) (loC i j) (hiC (c / 10000) i j) := by
  obtain ⟨c1, c2⟩ := chord_in h (chord_all i j hij)
  have o := ok _ (kind_lt i j hij) _ c1 c2
  rw [kind_ok i j hij] at o
  unfold loC hiC
  change SlotOK (g / 100) R2 (fun k => wt (CAP.slot 484 D.b (cls i j)) k) _ _ _
  cases e1 : adjacent refRow i j
  · cases e2 : lonely i j
    · rw [e1, e2] at o
      simp only [cond_false, kLo, kHi, List.getD_cons_succ, List.getD_cons_zero] at o
      norm_num at o ⊢
      exact o
    · rw [e1, e2] at o
      simp only [cond_false, cond_true, kLo, kHi, List.getD_cons_succ, List.getD_cons_zero] at o
      norm_num at o ⊢
      exact o
  · cases e2 : adjacent longRow i j
    · rw [e1, e2] at o
      simp only [cond_false, cond_true, kLo, kHi, List.getD_cons_succ, List.getD_cons_zero] at o
      norm_num at o ⊢
      exact o
    · rw [e1, e2] at o
      simp only [cond_true, kLo, kHi, List.getD_cons_zero] at o
      norm_num at o ⊢
      exact o

/-- The constants of the upper bounds of the chords: `C / 2 ^ 34 ≥ hi² - (S / 2 ^ 20)² + 2 ^ (-30)`. -/
def winOk (C S hi : ℕ) : Bool :=
  Nat.ble (Nat.add (Nat.mul (Nat.mul hi hi) 1099511627776) 102400000000) (Nat.add (Nat.mul C 6400000000) (Nat.mul (Nat.mul S S) 100000000))

theorem winOk_sound {C S hi : ℕ} (h : winOk C S hi = true) {s : ℝ} (hs : (S : ℝ) < 2 ^ 20 * s) : WinC C (hi / 10000) s := by
  have h := Nat.le_of_ble_eq_true h
  have h : hi * hi * 1099511627776 + 102400000000 ≤ C * 6400000000 + S * S * 100000000 := h
  have h : (hi : ℝ) * hi * 1099511627776 + 102400000000 ≤ C * 6400000000 + S * S * 100000000 := by exact_mod_cast h
  have s0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have t : (S : ℝ) * S ≤ (2 ^ 20 * s) * (2 ^ 20 * s) := mul_le_mul hs.le hs.le s0 (s0.trans hs.le)
  unfold WinC
  rw [div_pow]
  norm_num at t ⊢
  linarith

/-- The constants of all classes. -/
def WinsOk (T c : ℕ) : Prop := ∀ k < 35, winOk (CAP.slot 40 T k) (sN k) (kHi c (kind k)) = true

theorem win_all {D : Dat} {c : ℕ} {a₁ b₁ c₁ d₁ : ℝ} (h : Critical a₁ b₁ c₁ d₁) (ok : WinsOk D.c c) {i j : Fin 28}
    (hij : i < j) : WinC (prD D i j).c (hiC (c / 10000) i j) ‖conf a₁ b₁ c₁ d₁ i - conf a₁ b₁ c₁ d₁ j‖ := by
  have o := winOk_sound (ok _ (kind_lt i j hij)) (chord_in h (chord_all i j hij)).1
  rw [kind_ok i j hij] at o
  have e : hiC (c / 10000) i j = ((kHi c (cond (adjacent refRow i j) (cond (adjacent longRow i j) 0 1) (cond (lonely i j) 3 2)) : ℕ) : ℝ) / 10000 := by
    unfold hiC
    cases e1 : adjacent refRow i j
    · cases e2 : lonely i j <;>
        simp only [cond_false, cond_true, kHi, List.getD_cons_succ, List.getD_cons_zero] <;> norm_num
    · cases e2 : adjacent longRow i j <;>
        simp only [cond_false, cond_true, kHi, List.getD_cons_succ, List.getD_cons_zero] <;> norm_num
  rw [e]
  exact o

end T28.Ref.Cert
