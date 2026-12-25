import T28.Rows

/-! # The main theorem from the statements of the parts -/

namespace T28
open Finset CaseGeometry

/-- The statement of the main theorem, in the notation of `T28/Model.lean` and `T28/Interface.lean`. -/
def Thm28 : Prop :=
    ∃ a b c d : ℝ, Critical a b c d ∧
      (∀ a' b' c' d' : ℝ, Critical a' b' c' d' → a' = a ∧ b' = b ∧ c' = c ∧ d' = d) ∧
      a0 < a ∧ a < a0 + 1 / 10 ^ 100 ∧ b0 < b ∧ b < b0 + 1 / 10 ^ 100 ∧
      c0 < c ∧ c < c0 + 1 / 10 ^ 100 ∧ d0 < d ∧ d < d0 + 1 / 10 ^ 100 ∧
      e0 < F a b c d ∧ F a b c d < e0 + 1 / 10 ^ 100 ∧ admissible (conf a b c d) ∧
      (∀ Y : Config, admissible Y → F a b c d ≤ energy Y ∧ (energy Y = F a b c d ↔ Congruent Y (conf a b c d))) ∧
      ∀ R : V ≃ₗᵢ[ℝ] V, Set.range (R ∘ conf a b c d) = Set.range (conf a b c d) ↔ Symm12 R

/-- A minimizer is congruent to the reference configuration. -/
theorem minimizer_congruent (h19 : S19) {FL : List ℕ} (hs : SHull FL) (ho : SOut FL) (hn : SNear)
    {Y : Config} (hy : minimizes Y) {a b c d : ℝ} (cr : Critical a b c d) : Congruent Y (conf a b c d) := by
  let A := chooseFacets hy.1 (by norm_num : (0 : ℝ) ≤ 0.838) (h19 Y hy)
  obtain ⟨r, hr, row⟩ := hs Y hy A
  rcases ho r hr with e | no
  · obtain ⟨σ, h, g, H, near, le⟩ := hn Y hy A (e ▸ row) a b c d cr
    exact congruent_perm σ (H.minimizer cr (minimizes_perm hy σ) near le)
  · exact absurd row (no Y hy A)

theorem main (h06 : S06) (h19 : S19) {FL : List ℕ} (hs : SHull FL) (ho : SOut FL) (hn : SNear) : Thm28 := by
  obtain ⟨a, b, c, d, cr, un, a1, a2, b1, b2, c1, c2, d1, d2, e1, e2, ad, sy⟩ := h06
  refine ⟨a, b, c, d, cr, un, a1, a2, b1, b2, c1, c2, d1, d2, e1, e2, ad, fun Y hy => ?_, sy⟩
  obtain ⟨Z, hz⟩ := exists_minimizer Y hy
  have e : energy Z = F a b c d := energy_congruent (minimizer_congruent h19 hs ho hn hz cr)
  refine ⟨e ▸ hz.2 Y hy, fun h => ?_, fun h => energy_congruent h⟩
  exact minimizer_congruent h19 hs ho hn ⟨hy, fun W hw => h ▸ e ▸ hz.2 W hw⟩ cr

end T28
#print axioms T28.main
