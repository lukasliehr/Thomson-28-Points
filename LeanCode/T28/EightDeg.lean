import T28.EightOne
import T28.EightR0001
import T28.EightR002
import T28.EightR021
import T28.EightI71
import T28.EightE00
import T28.EightI10
import T28.EightI22
import T28.EightI37

/-! # Every hull degree of a minimizer is at most 7

`R0001`: no degree is 9 or more; `R002`: not two vertices of degree 8; `R021`: not one vertex of degree 8 with two of degree 7;
one vertex of degree 8 and `n7 = 1`: `I71`; `n7 = 0`: `E00`, `I10`, `I22`, `I37` for `n4 = 0`, `1`, `2`, `3..7`. -/
namespace T28.C8
open T28.CaseGeometry

theorem shut_mono {P Q : ℕ → ℕ → ℕ → Prop} (h : ∀ x y z, Q x y z → P x y z) (H : Shut8 P) : Shut8 Q := fun Y hY A le q => H Y hY A le (h _ _ _ q)

/-- the hypothesis of the plan in `T28/GenHull.lean` -/
theorem sdeg (h07 : Known) : T28.Gen.SDeg :=
  deg_le_of (L := [(0, 13, 2, 13), (0, 7, 1, 1), (0, 0, 0, 0), (1, 1, 0, 0), (2, 2, 0, 0), (3, 7, 0, 0)]) (LW := []) h07 (R0001.top h07) (R002.top h07) (by decide +kernel)
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨shut_mono (fun x y z h => ⟨Nat.zero_le _, h.2.1.1, h.2.2.ge⟩) (R021.top h07), I71.top h07, E00.top h07, I10.top h07, I22.top h07, I37.top h07⟩)
    (by simp)

theorem deg_le (h07 : Known) : ∀ Y, minimizes Y → ∀ (A : Faceted Y) (v : Fin 28), (A.atlas.nbr v).card ≤ 7 := sdeg h07
end T28.C8
#print axioms T28.C8.deg_le
#print axioms T28.C8.sdeg
#check @T28.C8.sdeg
