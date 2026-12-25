import T28.GenWSame
import T28.GenClose

/-! # Two large kernel checks in pieces

Lean keeps all intermediate results of one theorem in memory. The list of the faces of a class certificate (`loop1`) and the comparison of two lists of hulls
(`mirL`) are therefore checked in several theorems, each for a part of the first corners or of the hulls. -/
noncomputable section
namespace T28.Cls

/-! ## The faces of a certificate -/

/-- `loop1` for the first `n` corners `q0` only; the faces are at the beginning of the second list -/
def loopN (A n : ℕ) : List ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → List ℕ → Bool) (fun _ _ => true) (fun _ ih Q L =>
    List.rec (motive := fun _ => Bool) true (fun q0 t _ => loop2 A q0 (q0 :: t) L fun L' => ih t L') Q) n

theorem loopN_sound {A : ℕ} : ∀ {n : ℕ} {Q L : List ℕ}, Q.Pairwise (· < ·) → loopN A n Q L = true →
    ∀ q0 ∈ Q.take n, ∀ q1 ∈ Q, ∀ q2 ∈ Q, q0 ≤ q1 → q1 ≤ q2 → use A q0 q1 q2 = true → code q0 q1 q2 ∈ L
  | 0, _, _, _, _ => by simp
  | _ + 1, [], _, _, _ => by simp
  | n + 1, q :: Q, L, p, h => by
    have h : loop2 A q (q :: Q) L (fun L' => loopN A n Q L') = true := h
    obtain ⟨L1, s1, h, H1⟩ := loop2_sound p h
    have H := loopN_sound (List.pairwise_cons.mp p).2 h
    have lt := (List.pairwise_cons.mp p).1
    intro q0 m0 q1 m1 q2 m2 l1 l2 u
    rw [List.take_succ_cons] at m0
    rcases List.mem_cons.mp m0 with e0 | n0
    · subst e0; exact H1 q1 m1 q2 m2 l2 u
    · have n0' := List.mem_of_mem_take n0
      rcases List.mem_cons.mp m1 with e1 | n1
      · exact absurd (lt q0 n0') (not_lt.mpr (e1 ▸ l1))
      · rcases List.mem_cons.mp m2 with e2 | n2
        · exact absurd (lt q1 n1) (not_lt.mpr (e2 ▸ l2))
        · exact s1.subset (H q0 n0 q1 n1 q2 n2 l1 l2 u)

/-- all faces whose corners have the places `a, a + 1, ...` in `Q` -/
def FullFrom (D : CT) (Q F : List ℕ) (a : ℕ) : Prop := Full D (Q.drop a) F

theorem from_end {D : CT} {Q F : List ℕ} {a : ℕ} (h : Q.length ≤ a) : FullFrom D Q F a := by
  unfold FullFrom Full; rw [List.drop_eq_nil_of_le h]; simp

theorem from_step {D : CT} {Q F : List ℕ} {a c f : ℕ} (p : Q.Pairwise (· < ·)) (h : loopN D.A c (Q.drop a) (F.drop f) = true) (r : FullFrom D Q F (a + c)) :
    FullFrom D Q F a := by
  have p' : (Q.drop a).Pairwise (· < ·) := p.sublist (List.drop_sublist _ _)
  have e : (Q.drop a).drop c = Q.drop (a + c) := by rw [List.drop_drop]
  have p2 := p'
  rw [← List.take_append_drop c (Q.drop a), List.pairwise_append] at p2
  intro q0 m0 q1 m1 q2 m2 l1 l2 u
  have sp : ∀ {x}, x ∈ Q.drop a → x ∈ (Q.drop a).take c ∨ x ∈ (Q.drop a).drop c := fun {x} m => by
    rw [← List.mem_append, List.take_append_drop]; exact m
  rcases sp m0 with n0 | n0
  · exact List.mem_of_mem_drop (loopN_sound p' h q0 n0 q1 m1 q2 m2 l1 l2 u)
  · have up : ∀ {x}, x ∈ Q.drop a → q0 ≤ x → x ∈ (Q.drop a).drop c := fun {x} m le =>
      (sp m).resolve_left fun n => absurd (p2.2.2 x n q0 n0) (not_lt.mpr le)
    have n1 := up m1 l1
    have n2 := up m2 (l1.trans l2)
    rw [e] at n0 n1 n2
    exact r q0 n0 q1 n1 q2 n2 l1 l2 u

theorem from_zero {D : CT} {Q F : List ℕ} (h : FullFrom D Q F 0) : Full D Q F := h

/-! ## The symmetry of the table of a certificate -/

/-- the test of `symm` for one address -/
def symI (M A n : ℕ) : Bool := and (Nat.beq (bit A n).toNat (bit A (flip n)).toNat) (force (ch M n) fun r => force (ch M (flip n)) fun s =>
  and (Nat.beq (ent r 0) (ent s 0)) (and (Nat.beq (ent r 24) (ent s 48)) (Nat.beq (ent r 72) (ent s 72))))
def symR (M A a m : ℕ) : Bool := Nat.rec (motive := fun _ => Bool) true (fun k ih => and (symI M A (Nat.add a k)) ih) m

theorem symm_succ {M A n : ℕ} (h : symm M A n = true) (i : symI M A n = true) : symm M A (n + 1) = true := by
  have i : and (Nat.beq (bit A n).toNat (bit A (flip n)).toNat) (and (Nat.beq (ent (ch M n) 0) (ent (ch M (flip n)) 0))
    (and (Nat.beq (ent (ch M n) 24) (ent (ch M (flip n)) 48)) (Nat.beq (ent (ch M n) 72) (ent (ch M (flip n)) 72)))) = true := i
  simp only [Bool.and_eq_true] at i
  obtain ⟨e4, e3, e2, e1⟩ := i
  show (Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false (symm M A n)
      (Nat.beq (bit A n).toNat (bit A (flip n)).toNat)) (Nat.beq (ent (ch M n) 0) (ent (ch M (flip n)) 0)))
      (Nat.beq (ent (ch M n) 24) (ent (ch M (flip n)) 48))) (Nat.beq (ent (ch M n) 72) (ent (ch M (flip n)) 72)) : Bool) = true
  rw [e1, e2, e3, e4]; exact h
theorem symm_zero (M A : ℕ) : symm M A 0 = true := rfl
theorem symm_step {M A a : ℕ} (h : symm M A a = true) : ∀ {c : ℕ}, symR M A a c = true → symm M A (a + c) = true
  | 0, _ => h
  | c + 1, r => by
    have r : and (symI M A (a + c)) (symR M A a c) = true := r
    rw [Bool.and_eq_true] at r
    exact symm_succ (symm_step h r.2) r.1
theorem symm_add {M A n : ℕ} (a c : ℕ) (h : symm M A a = true) (r : symR M A a c = true) (e : a + c = n) : symm M A n = true := e ▸ symm_step h r

/-! ## The words of one degree -/

/-- the first letter in four pieces -/
theorem words_four {f : ℕ → ℕ → Bool} {K P s C : ℕ} (n : ℕ) (h0 : letter (words f K n) K P s C 0 = true) (h1 : letter (words f K n) K P s C 1 = true)
    (h2 : letter (words f K n) K P s C 2 = true) (h3 : letter (words f K n) K P s C 3 = true) : words f K (n + 1) P s C = true := by
  show (Bool.rec false (Bool.rec false (Bool.rec false (letter (words f K n) K P s C 3) (letter (words f K n) K P s C 2)) (letter (words f K n) K P s C 1))
    (letter (words f K n) K P s C 0) : Bool) = true
  rw [h0, h1, h2]; exact h3
end T28.Cls

namespace T28.GenW
open T28.Gen T28.Cls

/-! ## Two lists of hulls -/

/-- the hulls `a, ..., a + m - 1` of `HH` are the mirror images of those of `HL` -/
def mirA (HL HH a m : ℕ) : Bool := Nat.rec (motive := fun _ => Bool) true (fun k ih =>
  and (Gen.force (hullAt HH (Nat.add a k)) fun F => Gen.force (hullAt HL (Nat.add a k)) fun F' => mirr F F' (Nat.add a k)) ih) m
theorem mirA_ok {HL HH a : ℕ} : ∀ {m : ℕ}, mirA HL HH a m = true → ∀ k < m, mirr (hullAt HH (a + k)) (hullAt HL (a + k)) (a + k) = true
  | 0, _, _, hk => absurd hk (by omega)
  | m + 1, h, k, hk => by
    obtain ⟨h1, h2⟩ := and_iff.mp h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with l | rfl
    · exact mirA_ok h2 k l
    · exact h1

def MirFrom (HL HH m a : ℕ) : Prop := ∀ k, a ≤ k → k < m → mirr (hullAt HH k) (hullAt HL k) k = true
theorem mir_end {HL HH m a : ℕ} (h : m ≤ a) : MirFrom HL HH m a := fun k h1 h2 => absurd h2 (by omega)
theorem mir_step {HL HH m a c : ℕ} (h : mirA HL HH a c = true) (r : MirFrom HL HH m (a + c)) : MirFrom HL HH m a := fun k h1 h2 => by
  by_cases l : k < a + c
  · have := mirA_ok h (k - a) (by omega)
    rwa [show a + (k - a) = k by omega] at this
  · exact r k (by omega) h2

/-- the numbers of a list as a set of bits (as `T28.Gen.mask` in GenListA) -/
def mask (L : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun k _ m => Nat.lor (Nat.shiftLeft 1 k) m) L
theorem mask_mem : ∀ (L : List ℕ) (k : ℕ), (mask L).testBit k = true → k ∈ L
  | [], k, h => by simp [mask] at h
  | a :: L, k, h => by
    have e : mask (a :: L) = (1 <<< a) ||| mask L := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow] at h
    rcases h with h | h
    · rw [of_decide_eq_true h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mask_mem L k h)
theorem mem_of_mask {L : List ℕ} {n : ℕ} (c : Nat.beq (mask L) (Nat.sub (Nat.shiftLeft 1 n) 1) = true) {k : ℕ} (hk : k < n) : k ∈ L := by
  refine mask_mem L k ?_
  rw [Nat.eq_of_beq_eq_true c]
  show ((1 <<< n) - 1).testBit k = true
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hk

/-- `done_none` with the mirror images in pieces -/
theorem done_parts (h07 : Known) {FL : List ℕ} {HL HH nH a b : ℕ} {L : List ℕ} (h : Among HH nH a b) (mir : MirFrom HL HH nH 0)
    (sub : Nat.beq (mask L) (Nat.sub (Nat.shiftLeft 1 nH) 1) = true) (no : ∀ k ∈ L, NoHull (hullAt HL k)) : Done FL fun x y => x = a ∧ y = b := by
  rintro Y hY A h7 ⟨ha, hb⟩
  obtain ⟨k, hk, fit⟩ := h Y hY A h7 ha hb
  have R : RowOr FL (hullAt HL k) := .inr (no k (mem_of_mask sub hk))
  exact (R.ends h07).mirr h07 (mir k (Nat.zero_le _) hk) Y hY A h7 fit
end T28.GenW
#print axioms T28.Cls.from_step
#print axioms T28.GenW.done_parts
