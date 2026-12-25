import T28.GenNineUse

/-! # Searched classes without prices

The table of the class is zero and the budget is 0, so the search lists every triangulation with the given degrees.
Nothing has to be known about the energy of a star. `C00` is the same as `free` of `T28/GenJoin.lean`. -/

noncomputable section
namespace T28.Gen
open Finset T28.Hull27 T28.Hull27.Atlas CaseGeometry T28.Cls

/-- the class data without prices -/
def C00 : Gen.Cls := ⟨0, .row 0⟩

theorem sl_C00 (h : ℕ) (ds : List ℕ) : C00.sl h ds = 0 := by
  show (0 : ℕ) / _ % _ = 0
  rw [Nat.zero_div, Nat.zero_mod]

theorem tabOk_C00 : TabOk C00.t := free_tab

/-- **Input of a search without prices** -/
theorem zero_input (h07 : Known) {Y : Config} (hY : minimizes Y) (A : Faceted Y) (h7 : ∀ v, (A.atlas.nbr v).card ≤ 7) {a n5 n6 b : ℕ}
    (e5 : n5 + 2 * a = 12 + b) (e6 : n6 + 2 * b = 16 + a)
    (ha : Cls.cn A.atlas 0 = a) (hb : Cls.cn A.atlas 3 = b) : Input A.atlas (fun _ => 0) C00 [a, n5, n6, b] :=
  free_input h07 hY A h7 ha hb e5 e6

/-- **A searched class without prices** -/
theorem search_zero (h07 : Known) {H : ℕ → ℕ → Bool} {HH nH n5 n6 a b : ℕ}
    (h : Search (orJ (sumJ []) (orJ (nineJ H) (hullJ HH nH))) C00 [a, n5, n6, b]) (good : goodHulls HH nH 0 = true)
    (e5 : n5 + 2 * a = 12 + b) (e6 : n6 + 2 * b = 16 + a) (no : None9 H) :
    Among HH nH a b := fun Y hY A h7 ha hb =>
  flip2 _ _ (zero_input h07 hY A h7 e5 e6 ha hb) h good (fun E hE => absurd hE List.not_mem_nil) (no Y hY A h7)

end T28.Gen
#print axioms T28.Gen.search_zero
