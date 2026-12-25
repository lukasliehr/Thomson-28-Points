import T28.GenWRoot
import T28.GenPackU

/-! # Short data of the test with nine labels, for the search from a vertex of degree 7 -/
noncomputable section
namespace T28.GenW
open T28.Gen T28.Hull27
theorem SearchV.long {IX : Tr} {H : ℕ → ℕ → Bool} {D E : List Gen.Cls} {HH nH : ℕ} {C : Gen.Cls} {N : List ℕ}
    (h : SearchV E (orJ (sumJ D) (orJ (nineL IX H) (hullJ HH nH))) C N) : SearchV E (orJ (sumJ D) (orJ (nineJ H) (hullJ HH nH))) C N := by
  have s : Sub (orJ (sumJ D) (orJ (nineL IX H) (hullJ HH nH))) (orJ (sumJ D) (orJ (nineJ H) (hullJ HH nH))) := (Sub.refl _).or ((nineL_sub IX H).or (Sub.refl _))
  exact fun T c I v n1 n2 => h T c I v (s.never n1) (s.never n2)
end T28.GenW
#print axioms T28.GenW.SearchV.long
