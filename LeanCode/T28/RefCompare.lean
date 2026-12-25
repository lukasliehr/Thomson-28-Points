import T28.RefAlign
import T28.RefStat
import T28.Stationary

/-! The stationary comparison with the reference: the statement, in the labels of `conf`, and its form for minimizers.
The proofs are in `T28/RefCompareA.lean` and `T28/RefCompareB.lean`. -/

namespace T28.Ref
open Finset CaseGeometry
noncomputable section

/-- The twelve longest edges of the reference (chord 0.8138), in the format of `refRow`. -/
def longRow : ℕ := 0x2000000010000000800000004000000040000000800000001000000020000000100000002000000040000000800002410000018200000814000004280

/-- The pair has no common neighbour in the graph of the reference. -/
def lonely (i j : Fin 28) : Bool := (List.finRange 28).all fun k => !(adjacent refRow i k && adjacent refRow j k)

/-- The hypotheses on the chords of a configuration, labelled as `conf`: edges of `refRow` are at most `0.9`, except that the
twelve edges of `longRow` may reach `c`; other pairs are at least `0.9`, and at least `1.12` without a common neighbour. -/
structure Near (c : ℝ) (Y : Config) : Prop where
  far : ∀ i j, i ≠ j → 0.562 ≤ chord Y i j
  short : ∀ i j, adjacent refRow i j = true → adjacent longRow i j = false → chord Y i j ≤ 0.9
  long : ∀ i j, adjacent longRow i j = true → chord Y i j ≤ c
  apart : ∀ i j, i ≠ j → adjacent refRow i j = false → 0.9 ≤ chord Y i j
  alone : ∀ i j, i ≠ j → adjacent refRow i j = false → lonely i j = true → 1.12 ≤ chord Y i j

/-- **The stationary comparison** for the bound `c` of the twelve longest edges and the bound `g` of the Gram distance. -/
def Compare (c g : ℝ) : Prop := ∀ a₁ b₁ c₁ d₁, Critical a₁ b₁ c₁ d₁ → ∀ Y : Config, admissible Y → stationary Y → Near c Y →
  gram (conf a₁ b₁ c₁ d₁) Y ≤ g → energy (conf a₁ b₁ c₁ d₁) < energy Y ∨ Congruent Y (conf a₁ b₁ c₁ d₁)

/-- The form for minimizers. -/
theorem Compare.minimizer {c g : ℝ} (H : Compare c g) {a₁ b₁ c₁ d₁ : ℝ} (h : Critical a₁ b₁ c₁ d₁) {Y : Config}
    (hY : minimizes Y) (n : Near c Y) (hg : gram (conf a₁ b₁ c₁ d₁) Y ≤ g) : Congruent Y (conf a₁ b₁ c₁ d₁) := by
  rcases H a₁ b₁ c₁ d₁ h Y hY.1 (stationary_of_minimizes hY) n hg with e | e
  · exact absurd (hY.2 _ h.admissible) (not_le.mpr e)
  · exact e

theorem longRow_edge : ∀ i j : Fin 28, adjacent longRow i j = true → adjacent refRow i j = true := by decide +kernel

/-- A minimizer whose hull is the reference hull after the relabelling `σ`, with long edges only at the places of
`longRow` and with chords at most `c` there, satisfies the hypotheses. For `c = 0.9` no edge is long. -/
theorem near_of_hull (h7 : S07) (h9 : S09) (h11 : S11) {c : ℝ} {Y : Config} (hY : minimizes Y) (A : Faceted Y)
    {σ : Equiv.Perm Label} (e : ∀ i j, adjacent A.mask (σ i) (σ j) = adjacent refRow i j)
    (hs : ∀ i j, adjacent refRow i j = true → adjacent longRow i j = false → chord Y (σ i) (σ j) ≤ 0.9)
    (hl : ∀ i j, adjacent longRow i j = true → chord Y (σ i) (σ j) ≤ c) : Near c (Y ∘ σ) := by
  have ne : ∀ {i j : Label}, i ≠ j → σ i ≠ σ j := fun h => σ.injective.ne h
  have ed : ∀ i j, Contact Y (σ i) (σ j) → adjacent refRow i j = true := fun i j h => by
    have := h11 Y hY A (σ i) (σ j) h
    rwa [Faceted.Edge, e] at this
  have ap : ∀ i j, i ≠ j → adjacent refRow i j = false → 0.9 < chord Y (σ i) (σ j) := by
    intro i j hij hr
    by_contra hc
    exact Bool.false_ne_true (hr.symm.trans (ed i j ⟨ne hij, not_lt.mp hc⟩))
  refine ⟨fun i j hij => ((h7 Y hY).2 _ _ (ne hij)).le, hs, hl, fun i j hij hr => (ap i j hij hr).le, fun i j hij hr hn => ?_⟩
  by_contra hc
  obtain ⟨k, hk⟩ := h9 Y hY (σ i) (σ j) (by linarith [ap i j hij hr]) ((not_le.mp hc).le.trans (by norm_num))
  simp only [common, mem_filter, mem_univ, true_and] at hk
  have k1 := ed i (σ.symm k) (by rw [Equiv.apply_symm_apply]; exact hk.1)
  have k2 := ed j (σ.symm k) (by rw [Equiv.apply_symm_apply]; exact hk.2)
  have := List.all_eq_true.mp hn (σ.symm k) (List.mem_finRange _)
  rw [k1, k2] at this
  exact Bool.false_ne_true this

end
end T28.Ref
