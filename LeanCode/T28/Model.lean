import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Definitions of the statement of `Showcase.lean`: configurations of 28 unit vectors, the energy
and the reference family. -/

open scoped BigOperators

namespace T28

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev Label := Fin 28
abbrev Config := Fin 28 → V

noncomputable def energy (X : Fin 28 → V) : ℝ :=
  ∑ i : Fin 28, ∑ j : Fin 28, if i < j then (‖X i - X j‖)⁻¹ else (0 : ℝ)

def admissible (X : Fin 28 → V) : Prop := Function.Injective X ∧ ∀ i, ‖X i‖ = 1

/-- The family of all orbits of `(1,1,1)`, `(a,b,1)`, `(c,1,d)`, scaled to the sphere, under the cyclic permutations
of the coordinates and the changes of two signs. Point `i` has the signs number `i % 4`; the labels `0..3`, `4..15`, `16..27`
belong to the three orbits, and in the last two the coordinates are turned by `(i - 4) / 4 % 3` places. -/
noncomputable def conf (a b c d : ℝ) (i : Fin 28) : V :=
  let p : Fin 3 → ℝ := if i.val < 4 then ![1, 1, 1] else if i.val < 16 then ![a, b, 1] else ![c, 1, d]
  let n : ℝ := Real.sqrt (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)
  let k : Fin 3 := Fin.ofNat 3 ((i.val - 4) / 4)
  let s : ℕ := i.val % 4
  !₂[(if s = 2 ∨ s = 3 then -1 else 1) * p (0 - k) / n, (if s = 1 ∨ s = 3 then -1 else 1) * p (1 - k) / n,
    (if s = 1 ∨ s = 2 then -1 else 1) * p (2 - k) / n]

/-- The energy of the reference family. -/
noncomputable def F (a b c d : ℝ) : ℝ := energy (conf a b c d)

def Congruent (Y X : Config) : Prop :=
  ∃ (R : V ≃ₗᵢ[ℝ] V) (σ : Equiv.Perm (Fin 28)), ∀ i, Y i = R (X (σ i))

end T28
