import T28.HullCertPLib

/-! # The check of the orders of the types in pieces

Lean keeps all intermediate results of one theorem in memory, here for each type a shifted copy of the data of all types.
The check `orders` is therefore done for ranges of types, each in a theorem of its own. -/
namespace T28.HC1

/-- the first `c` types from `j` on, then the other `n` -/
theorem orders_cut {B nB P O m : ℕ} (j c n : ℕ) (h : orders B nB P O c j = true) (k : orders B nB P O n (j + c) = true) (e : c + n = m) :
    orders B nB P O m j = true := by
  subst e
  induction c generalizing j with
  | zero => rw [Nat.zero_add]; exact k
  | succ c ih =>
    rw [Nat.succ_add]
    obtain ⟨a, b⟩ := and2_iff.mp h
    refine and2_iff.mpr ⟨a, ih (j + 1) b ?_⟩
    rwa [Nat.add_right_comm, Nat.add_assoc] 
end T28.HC1
#print axioms T28.HC1.orders_cut
