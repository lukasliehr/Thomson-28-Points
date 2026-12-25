import T28.GenMirror

/-! # A searched class whose hulls are all excluded

The hulls of the list `HL` are the mirror images of the hulls of the search (`mirL`). -/
noncomputable section
namespace T28.GenW
open T28.Gen T28.Cls

theorem done_none (h07 : Known) {FL : List ℕ} {HL HH nH a b : ℕ} {L : List ℕ} (h : Among HH nH a b) (mir : mirL HL HH 0 nH = true)
    (sub : (List.range nH).all (fun k => L.elem k) = true) (no : ∀ k ∈ L, NoHull (hullAt HL k)) : Done FL fun x y => x = a ∧ y = b :=
  h.mirror h07 (nL := nH) (fun k hk => .inr (no k (List.elem_iff.mp (List.all_eq_true.mp sub k (List.mem_range.mpr hk))))) mir (by omega)
end T28.GenW
#print axioms T28.GenW.done_none
