import T28.RefCompare

/-! # The statements about the hull of a minimizer that the main theorem needs

`FL` is the list of the hulls that are left after the search; one of them is the hull `Ref.refRow` of the reference configuration. -/
noncomputable section
namespace T28
open CaseGeometry

/-- The hull is the given one, after a relabelling. -/
def IsRow {Y : Config} (A : Faceted Y) (r : ℕ) : Prop :=
  ∃ σ : Equiv.Perm Label, ∀ i j, adjacent A.mask (σ i) (σ j) = adjacent r i j

/-- The hull of every minimizer is a row of the list. The same as `T28.Gen.AllRows`. -/
def SHull (FL : List ℕ) : Prop := ∀ Y, minimizes Y → ∀ A : Faceted Y, ∃ r ∈ FL, IsRow A r
/-- The hull `r` is impossible for a minimizer. -/
def Out (r : ℕ) : Prop := ∀ Y, minimizes Y → ∀ A : Faceted Y, ¬ IsRow A r
/-- All rows of the list except the reference hull are impossible. -/
def SOut (FL : List ℕ) : Prop := ∀ r ∈ FL, r = Ref.refRow ∨ Out r
/-- A minimizer with the reference hull is so near the reference configuration that a stationary comparison applies. -/
def SNear : Prop := ∀ Y, minimizes Y → ∀ A : Faceted Y, IsRow A Ref.refRow → ∀ a b c d, Critical a b c d →
  ∃ (σ : Equiv.Perm Label) (h g : ℝ), Ref.Compare h g ∧ Ref.Near h (Y ∘ σ) ∧ Ref.gram (conf a b c d) (Y ∘ σ) ≤ g

/-- With the reference hull as the only row nothing has to be excluded. -/
theorem SOut.one : SOut [Ref.refRow] := fun _ h => .inl (List.mem_singleton.mp h)

theorem energy_perm (Y : Config) (σ : Equiv.Perm Label) : energy (Y ∘ σ) = energy Y :=
  energy_congruent ⟨LinearIsometryEquiv.refl ℝ V, σ, fun _ => rfl⟩
theorem minimizes_perm {Y : Config} (h : minimizes Y) (σ : Equiv.Perm Label) : minimizes (Y ∘ σ) :=
  ⟨⟨h.1.1.comp σ.injective, fun i => h.1.2 (σ i)⟩, fun Z hz => (energy_perm Y σ).trans_le (h.2 Z hz)⟩
theorem congruent_perm {X Y : Config} (σ : Equiv.Perm Label) (h : Congruent (Y ∘ σ) X) : Congruent Y X := by
  obtain ⟨R, τ, e⟩ := h
  exact ⟨R, σ.symm.trans τ, fun i => by simpa using e (σ.symm i)⟩

end T28
