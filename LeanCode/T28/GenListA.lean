import T28.GenMirror
import T28.RefData
import T28.HullCertPA
import T28.HullCertPAT0
import T28.HullCertPAT1
import T28.HullCertPAT2
import T28.HullCertPAT3
import T28.HullCertPAT4
import T28.HullCertPAT5
import T28.HullCertPAT6
import T28.HullCertPAT7
import T28.HullCertPAT8
import T28.HullCertPAT9
import T28.HullCertPAT10
import T28.HullCertPAT11
import T28.HullCertPAT12
import T28.HullCertPAT13
import T28.HullCertPAT14
import T28.HullCertPAT15
import T28.HullCertPAT16
import T28.HullCertPAT17
import T28.HullCertPAT18
import T28.HullCertPAT19
import T28.HullCertPAT20
import T28.HullCertPAT21
import T28.HullCertPAT22
import T28.HullCertPAT23
import T28.HullCertPAT24
import T28.HullCertPAT25
import T28.HullCertPAT100
import T28.HullCertPAT101

/-! # The hulls of the list `A` (T28/GenRestA.lean) are impossible for a minimizer, except six

Hull 226 is the reference hull; the hulls 171, 211, 213, 219, 225 have theorems of their own. -/
noncomputable section
namespace T28.Gen
open T28.Cls

/-- the numbers of a list as a set of bits -/
def mask (L : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun k _ m => Nat.lor (Nat.shiftLeft 1 k) m) L
theorem mask_mem : ∀ (L : List ℕ) (k : ℕ), (mask L).testBit k = true → k ∈ L
  | [], k, h => by simp [mask] at h
  | a :: L, k, h => by
    have e : mask (a :: L) = (1 <<< a) ||| mask L := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow] at h
    rcases h with h | h
    · rw [of_decide_eq_true h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mask_mem L k h)
theorem all_of_mask {P : ℕ → Prop} {L : List ℕ} {n : ℕ} (h : ∀ k ∈ L, P k) (c : Nat.beq (mask L) (Nat.sub (Nat.shiftLeft 1 n) 1) = true) : ∀ k < n, P k := fun k hk => by
  refine h k (mask_mem L k ?_)
  rw [Nat.eq_of_beq_eq_true c]
  show ((1 <<< n) - 1).testBit k = true
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hk

theorem RowOr.app {FL L M : List ℕ} (h : ∀ k ∈ L, RowOr FL (hullAt A.HL k)) (g : ∀ k ∈ M, RowOr FL (hullAt A.HL k)) : ∀ k ∈ L ++ M, RowOr FL (hullAt A.HL k) :=
  fun k hk => (List.mem_append.mp hk).elim (h k) (g k)
theorem RowOr.no {FL L : List ℕ} (h : ∀ k ∈ L, NoHull (hullAt A.HL k)) : ∀ k ∈ L, RowOr FL (hullAt A.HL k) := fun k hk => .inr (h k hk)

/-- the hulls without a certificate in the files HullCertPA* -/
structure Left5 : Prop where
  h171 : NoHull (hullAt A.HL 171)
  h211 : NoHull (hullAt A.HL 211)
  h213 : NoHull (hullAt A.HL 213)
  h219 : NoHull (hullAt A.HL 219)
  h225 : NoHull (hullAt A.HL 225)

/-- hull 226 is the reference hull -/
theorem ref226 : rowChk (hullAt A.HL 226) Ref.refRow [5, 20, 8, 24, 15, 18, 10, 13, 21, 4, 25, 7, 3, 22, 6, 26, 1, 27, 2, 28, 14, 19, 9, 23, 12, 11, 17, 16] = true := by decide +kernel

theorem six (R : Left5) : ∀ k ∈ [171, 211, 213, 219, 225, 226], RowOr [Ref.refRow] (hullAt A.HL k) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨.inr R.h171, .inr R.h211, .inr R.h213, .inr R.h219, .inr R.h225, .inl ⟨_, List.mem_cons_self, _, ref226⟩⟩

def LA : List ℕ := T28.HC1.PA.L ++ (T28.HC1.PAT0.L ++ (T28.HC1.PAT1.L ++ (T28.HC1.PAT2.L ++ (T28.HC1.PAT3.L ++ (T28.HC1.PAT4.L ++ (T28.HC1.PAT5.L ++ (T28.HC1.PAT6.L ++ (T28.HC1.PAT7.L ++ (T28.HC1.PAT8.L ++ (T28.HC1.PAT9.L ++ (T28.HC1.PAT10.L ++ (T28.HC1.PAT11.L ++ (T28.HC1.PAT12.L ++ (T28.HC1.PAT13.L ++ (T28.HC1.PAT14.L ++ (T28.HC1.PAT15.L ++ (T28.HC1.PAT16.L ++ (T28.HC1.PAT17.L ++ (T28.HC1.PAT18.L ++ (T28.HC1.PAT19.L ++ (T28.HC1.PAT20.L ++ (T28.HC1.PAT21.L ++ (T28.HC1.PAT22.L ++ (T28.HC1.PAT23.L ++ (T28.HC1.PAT24.L ++ (T28.HC1.PAT25.L ++ (T28.HC1.PAT100.L ++ (T28.HC1.PAT101.L ++ ([171, 211, 213, 219, 225, 226])))))))))))))))))))))))))))))
/-- **every hull of the list `A` is the reference hull or impossible** -/
theorem listA (h07 : Known) (R : Left5) : ∀ k < A.nL, RowOr [Ref.refRow] (hullAt A.HL k) :=
  all_of_mask (L := LA) (RowOr.app (.no (T28.HC1.PA.all h07)) (.app (.no (T28.HC1.PAT0.all h07)) (.app (.no (T28.HC1.PAT1.all h07)) (.app (.no (T28.HC1.PAT2.all h07)) (.app (.no (T28.HC1.PAT3.all h07)) (.app (.no (T28.HC1.PAT4.all h07)) (.app (.no (T28.HC1.PAT5.all h07)) (.app (.no (T28.HC1.PAT6.all h07)) (.app (.no (T28.HC1.PAT7.all h07)) (.app (.no (T28.HC1.PAT8.all h07)) (.app (.no (T28.HC1.PAT9.all h07)) (.app (.no (T28.HC1.PAT10.all h07)) (.app (.no (T28.HC1.PAT11.all h07)) (.app (.no (T28.HC1.PAT12.all h07)) (.app (.no (T28.HC1.PAT13.all h07)) (.app (.no (T28.HC1.PAT14.all h07)) (.app (.no (T28.HC1.PAT15.all h07)) (.app (.no (T28.HC1.PAT16.all h07)) (.app (.no (T28.HC1.PAT17.all h07)) (.app (.no (T28.HC1.PAT18.all h07)) (.app (.no (T28.HC1.PAT19.all h07)) (.app (.no (T28.HC1.PAT20.all h07)) (.app (.no (T28.HC1.PAT21.all h07)) (.app (.no (T28.HC1.PAT22.all h07)) (.app (.no (T28.HC1.PAT23.all h07)) (.app (.no (T28.HC1.PAT24.all h07)) (.app (.no (T28.HC1.PAT25.all h07)) (.app (.no (T28.HC1.PAT100.all h07)) (.app (.no (T28.HC1.PAT101.all h07)) (six R)))))))))))))))))))))))))))))) (by decide +kernel)

end T28.Gen
#print axioms T28.Gen.listA
