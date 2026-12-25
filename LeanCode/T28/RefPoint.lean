import T28.RefJet
import T28.Minimizer

/-! The points of the reference family through orbit, turn and signs; its inner products and energy. -/

namespace T28.Ref
open Finset
open scoped RealInnerProductSpace
noncomputable section

/-- The configuration of the family with the parameters `p`. -/
def cf (p : P4) : Config := conf (p 0) (p 1) (p 2) (p 3)

def zR (p : P4) (o m : ℕ) : ℝ := (jz realO (envR p) o m).v
def rR (p : P4) (o : ℕ) : ℝ := (jrad realO (envR p) o).v
def dotR (p : P4) (o r t s : ℕ) : ℝ := (jdot realO (envR p) o r t s).v
def sgR (s m : ℕ) : ℝ := cond (sneg s m) (-1) 1

/-- The point of the orbit `o` with the turn `k` and the signs `s`. -/
def pt (p : P4) (o k s : ℕ) : V :=
  !₂[sgR s 0 * zR p o (pl 0 k) * rR p o, sgR s 1 * zR p o (pl 1 k) * rR p o, sgR s 2 * zR p o (pl 2 k) * rR p o]

theorem inner_xyz (x y : V) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Real.inner_apply]

theorem ext3 {x y : V} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i <;> assumption

theorem norm_sq3 (x : V) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_xyz]; ring

section
variable (p : P4)
theorem z00 : zR p 0 0 = 1 := Nat.cast_one
theorem z01 : zR p 0 1 = 1 := Nat.cast_one
theorem z02 : zR p 0 2 = 1 := Nat.cast_one
theorem z10 : zR p 1 0 = p 0 := rfl
theorem z11 : zR p 1 1 = p 1 := rfl
theorem z12 : zR p 1 2 = 1 := Nat.cast_one
theorem z20 : zR p 2 0 = p 2 := rfl
theorem z21 : zR p 2 1 = 1 := Nat.cast_one
theorem z22 : zR p 2 2 = p 3 := rfl

theorem rR_eq (o : ℕ) : rR p o = (Real.sqrt (zR p o 0 ^ 2 + zR p o 1 ^ 2 + zR p o 2 ^ 2))⁻¹ := by
  simp only [pow_two]; rfl

theorem z_pos : ∀ o < 3, 0 < zR p o 0 ^ 2 + zR p o 1 ^ 2 + zR p o 2 ^ 2 := by
  intro o ho
  interval_cases o
  · rw [z00, z01, z02]; norm_num
  · rw [z10, z11, z12]; positivity
  · rw [z20, z21, z22]; positivity

theorem rz_sq {o : ℕ} (ho : o < 3) : (zR p o 0 ^ 2 + zR p o 1 ^ 2 + zR p o 2 ^ 2) * rR p o ^ 2 = 1 := by
  rw [rR_eq, inv_pow, Real.sq_sqrt (z_pos p o ho).le, mul_inv_cancel₀ (z_pos p o ho).ne']

theorem rR_pos {o : ℕ} (ho : o < 3) : 0 < rR p o := by
  rw [rR_eq]; exact inv_pos.mpr (Real.sqrt_pos.mpr (z_pos p o ho))
end

theorem pl00 : pl 0 0 = 0 := rfl
theorem pl01 : pl 0 1 = 2 := rfl
theorem pl02 : pl 0 2 = 1 := rfl
theorem pl10 : pl 1 0 = 1 := rfl
theorem pl11 : pl 1 1 = 0 := rfl
theorem pl12 : pl 1 2 = 2 := rfl
theorem pl20 : pl 2 0 = 2 := rfl
theorem pl21 : pl 2 1 = 1 := rfl
theorem pl22 : pl 2 2 = 0 := rfl

theorem ob_lt : ∀ i < 28, ob i < 3 := by decide
theorem tn_lt (i : ℕ) : tn i < 3 := Nat.mod_lt _ (by norm_num)
theorem sn_lt (i : ℕ) : sn i < 4 := Nat.mod_lt _ (by norm_num)

private theorem fin_sub : ∀ k m : Fin 3, ((m - k : Fin 3) : ℕ) = pl m k := by decide

private theorem vec_z (p : P4) (o : ℕ) (ho : o < 3) (m : Fin 3) :
    (![![1, 1, 1], ![p 0, p 1, 1], ![p 2, 1, p 3]] : Fin 3 → Fin 3 → ℝ) ⟨o, ho⟩ m = zR p o m := by
  interval_cases o <;> fin_cases m
  · exact (z00 p).symm
  · exact (z01 p).symm
  · exact (z02 p).symm
  · exact (z10 p).symm
  · exact (z11 p).symm
  · exact (z12 p).symm
  · exact (z20 p).symm
  · exact (z21 p).symm
  · exact (z22 p).symm

private theorem sign_eq : ∀ s < 4, ((if s = 2 ∨ s = 3 then -1 else 1 : ℝ) = sgR s 0) ∧
    ((if s = 1 ∨ s = 3 then -1 else 1 : ℝ) = sgR s 1) ∧ ((if s = 1 ∨ s = 2 then -1 else 1 : ℝ) = sgR s 2) := by
  intro s hs
  interval_cases s <;> refine ⟨?_, ?_, ?_⟩ <;>
    first | exact (if_pos (by decide)).trans rfl | exact (if_neg (by decide)).trans rfl

private theorem ob_eq : ∀ i : Fin 28, (i.val < 4 → ob i = 0) ∧ (¬ i.val < 4 → i.val < 16 → ob i = 1) ∧
    (¬ i.val < 16 → ob i = 2) := by decide +kernel

/-- The configuration in the form that the kernel uses. -/
theorem conf_eq (p : P4) (i : Fin 28) : cf p i = pt p (ob i) (tn i) (sn i) := by
  have ho := ob_lt i i.isLt
  have e : (if i.val < 4 then ![1, 1, 1] else if i.val < 16 then ![p 0, p 1, 1] else ![p 2, 1, p 3] : Fin 3 → ℝ) =
      (![![1, 1, 1], ![p 0, p 1, 1], ![p 2, 1, p 3]] : Fin 3 → Fin 3 → ℝ) ⟨ob i, ho⟩ := by
    by_cases h1 : i.val < 4
    · have : (⟨ob i, ho⟩ : Fin 3) = 0 := Fin.ext ((ob_eq i).1 h1)
      rw [this, if_pos h1]; rfl
    · by_cases h2 : i.val < 16
      · have : (⟨ob i, ho⟩ : Fin 3) = 1 := Fin.ext ((ob_eq i).2.1 h1 h2)
        rw [this, if_neg h1, if_pos h2]; rfl
      · have : (⟨ob i, ho⟩ : Fin 3) = 2 := Fin.ext ((ob_eq i).2.2 h2)
        rw [this, if_neg h1, if_neg h2]; rfl
  obtain ⟨s0, s1, s2⟩ := sign_eq (sn i) (sn_lt i)
  have tk : ((Fin.ofNat 3 ((i.val - 4) / 4) : Fin 3) : ℕ) = tn i := rfl
  have key (m : Fin 3) (σ : ℝ) : σ * (![![1, 1, 1], ![p 0, p 1, 1], ![p 2, 1, p 3]] : Fin 3 → Fin 3 → ℝ) ⟨ob i, ho⟩
      (m - Fin.ofNat 3 ((i.val - 4) / 4)) / Real.sqrt (zR p (ob i) 0 ^ 2 + zR p (ob i) 1 ^ 2 + zR p (ob i) 2 ^ 2) =
      σ * zR p (ob i) (pl m (tn i)) * rR p (ob i) := by
    rw [vec_z, fin_sub, tk, rR_eq, div_eq_mul_inv]
  have v0 := vec_z p (ob i) ho 0
  have v1 := vec_z p (ob i) ho 1
  have v2 := vec_z p (ob i) ho 2
  unfold cf conf pt
  simp only [e]
  rw [v0, v1, v2]
  change (!₂[(if sn i = 2 ∨ sn i = 3 then -1 else 1) * _ / _, (if sn i = 1 ∨ sn i = 3 then -1 else 1) * _ / _,
    (if sn i = 1 ∨ sn i = 2 then -1 else 1) * _ / _] : V) = _
  rw [s0, s1, s2]
  exact ext3 (key 0 _) (key 1 _) (key 2 _)

private theorem sneg_mul : ∀ s < 4, ∀ t < 4, ∀ k < 3, ∀ m < 3,
    (sneg s m ^^ sneg t m) = sneg (sback (Nat.xor s t) k) (pl m k) := by decide +kernel

theorem sgR_mul {s t k m : ℕ} (hs : s < 4) (ht : t < 4) (hk : k < 3) (hm : m < 3) :
    sgR s m * sgR t m = sgR (sback (Nat.xor s t) k) (pl m k) := by
  have h := sneg_mul s hs t ht k hk m hm
  unfold sgR
  rw [← h]
  cases sneg s m <;> cases sneg t m <;> simp

theorem sgR_sq (s m : ℕ) : sgR s m * sgR s m = 1 := by unfold sgR; cases sneg s m <;> simp

theorem jpm_v (s : Bool) (x y : J ℝ) : (jpm realO s x y).v = x.v + cond s (-1) 1 * y.v := by
  cases s
  · show x.v + y.v = _
    simp
  · show x.v - y.v = _
    simp [sub_eq_add_neg]

theorem dotR_eq (p : P4) (o r t s : ℕ) : dotR p o r t s = rR p o * rR p r *
    (sgR s 0 * (zR p o 0 * zR p r (pl 0 t)) + sgR s 1 * (zR p o 1 * zR p r (pl 1 t)) +
      sgR s 2 * (zR p o 2 * zR p r (pl 2 t))) := by
  unfold dotR jdot
  show _ * (jpm realO _ _ _).v = _
  rw [jpm_v, jpm_v, jpm_v]
  show _ * (((0 : ℕ) : ℝ) + _ + _ + _) = _
  rw [Nat.cast_zero, zero_add]
  rfl

theorem inner_pt (p : P4) {o r k l s t : ℕ} (hk : k < 3) (hl : l < 3) (hs : s < 4) (ht : t < 4) :
    ⟪pt p o k s, pt p r l t⟫ = dotR p o r ((l + 3 - k) % 3) (sback (Nat.xor s t) k) := by
  have e0 := sgR_mul hs ht hk (m := 0) (by norm_num)
  have e1 := sgR_mul hs ht hk (m := 1) (by norm_num)
  have e2 := sgR_mul hs ht hk (m := 2) (by norm_num)
  rw [inner_xyz, dotR_eq]
  simp only [pt, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  generalize sback (Nat.xor s t) k = q at *
  interval_cases k <;> interval_cases l <;>
    simp only [pl00, pl01, pl02, pl10, pl11, pl12, pl20, pl21, pl22, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod] at e0 e1 e2 ⊢ <;>
    rw [← e0, ← e1, ← e2] <;> ring

theorem inner_conf (p : P4) (i j : Fin 28) : ⟪cf p i, cf p j⟫ = dotR p (ob i) (ob j) (tn2 i j) (sg2 i j) := by
  rw [conf_eq, conf_eq, inner_pt p (tn_lt i) (tn_lt j) (sn_lt i) (sn_lt j)]
  rfl

theorem conf_unit (p : P4) (i : Fin 28) : ‖cf p i‖ = 1 := by
  have h : ‖cf p i‖ ^ 2 = 1 := by
    have z := rz_sq p (ob_lt i i.isLt)
    have hk := tn_lt i
    rw [conf_eq, norm_sq3]
    simp only [pt, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have q (m a b : ℝ) (hm : m * m = 1) : (m * a * b) ^ 2 = a ^ 2 * b ^ 2 := by
      linear_combination a ^ 2 * b ^ 2 * hm
    rw [q _ _ _ (sgR_sq _ _), q _ _ _ (sgR_sq _ _), q _ _ _ (sgR_sq _ _), ← z]
    generalize ob i = o
    generalize tn i = k at *
    interval_cases k <;>
      simp only [pl00, pl01, pl02, pl10, pl11, pl12, pl20, pl21, pl22, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod] <;> ring
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

theorem conf_chord (p : P4) (i j : Fin 28) :
    ‖cf p i - cf p j‖ = Real.sqrt (2 - 2 * dotR p (ob i) (ob j) (tn2 i j) (sg2 i j)) := by
  have e : ‖cf p i - cf p j‖ ^ 2 = 2 - 2 * dotR p (ob i) (ob j) (tn2 i j) (sg2 i j) := by
    rw [← inner_conf, norm_sub_sq_real, conf_unit, conf_unit]; ring
  rw [← e, Real.sqrt_sq (norm_nonneg _)]

theorem jsum_v (t : ℕ → J ℝ) (n : ℕ) : (jsum realO t n).v = ∑ k ∈ range n, (t k).v := by
  induction n with
  | zero => simp [jsum, jnat, jcst, realO]
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

theorem F_eq (p : P4) : energy (cf p) = (jsum realO (fun i => jsum realO (pairR p i) 28) 28).v := by
  rw [jsum_v, energy, ← Fin.sum_univ_eq_sum_range (fun i => (jsum realO (pairR p i) 28).v)]
  refine sum_congr rfl fun i _ => ?_
  rw [jsum_v, ← Fin.sum_univ_eq_sum_range (fun j => (pairR p i j).v)]
  refine sum_congr rfl fun j _ => ?_
  rw [conf_chord]
  by_cases h : i < j
  · have h' : Nat.blt i j = true := by rw [Nat.blt_eq]; exact h
    rw [if_pos h, pairR, h']
    simp only [cond_true, dotR, jterm, jinv, jinvAux, jsqrt, jsqrtAux, jsub, jmap, jmul, jnat, jcst, realO, Nat.cast_ofNat]
  · have h' : Nat.blt i j = false := by
      rw [← Bool.not_eq_true, Nat.blt_eq]; exact h
    rw [if_neg h, pairR, h']
    simp [jnat, jcst, realO]

end
end T28.Ref
