import T28.RefPairs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-! The symmetry maps of the reference family, and the vanishing of equivariant tangent fields. -/

namespace T28.Ref
open Finset Filter
open scoped RealInnerProductSpace Topology
noncomputable section

/-- A turn of the coordinates and the signs of the first two. -/
abbrev Key := Fin 3 × Bool × Bool
def sgn (s : Bool) : ℝ := cond s (-1) 1
theorem sgn_sq (s : Bool) : sgn s * sgn s = 1 := by cases s <;> norm_num [sgn]

def symFun (k : Key) (v : V) : V :=
  !₂[sgn k.2.1 * v (0 - k.1), sgn k.2.2 * v (1 - k.1), sgn k.2.1 * sgn k.2.2 * v (2 - k.1)]

/-- The sign of a map at the place `m`. -/
def kneg (k : Key) (m : Fin 3) : Bool := (![k.2.1, k.2.2, k.2.1 ^^ k.2.2] : Fin 3 → Bool) m

theorem symFun_apply (k : Key) (v : V) (m : Fin 3) : symFun k v m = sgn (kneg k m) * v (m - k.1) := by
  obtain ⟨q, s, t⟩ := k
  fin_cases m
  · rfl
  · rfl
  · show sgn s * sgn t * v (2 - q) = sgn (s ^^ t) * v (2 - q)
    cases s <;> cases t <;> simp [sgn]

private def symLin (k : Key) : V →ₗ[ℝ] V where
  toFun := symFun k
  map_add' x y := by
    ext m; simp only [symFun_apply, PiLp.add_apply]; ring
  map_smul' c x := by
    ext m; simp only [symFun_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private def symIso (k : Key) : V →ₗᵢ[ℝ] V where
  toLinearMap := symLin k
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖symFun k x‖ ^ 2 = ‖x‖ ^ 2
    have q (m : Fin 3) : symFun k x m ^ 2 = x (m - k.1) ^ 2 := by
      rw [symFun_apply]; linear_combination x (m - k.1) ^ 2 * sgn_sq (kneg k m)
    rw [norm_sq3, norm_sq3, q, q, q]
    generalize k.1 = j
    fin_cases j
    · show x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = _; ring
    · show x 2 ^ 2 + x 0 ^ 2 + x 1 ^ 2 = _; ring
    · show x 1 ^ 2 + x 2 ^ 2 + x 0 ^ 2 = _; ring

def symMap (k : Key) : V ≃ₗᵢ[ℝ] V := (symIso k).toLinearIsometryEquiv rfl

theorem symMap_apply (k : Key) (v : V) : symMap k v = symFun k v := rfl

/-- The action on the labels. -/
def perm (k : Key) (i : Fin 28) : Fin 28 :=
  let t := (tn i + k.1.val) % 3
  let q := cond k.2.1 (cond k.2.2 3 2) (cond k.2.2 1 0)
  let s := Nat.xor q (cond (Nat.beq (sn i) 0) 0 ((sn i + 2 + k.1.val) % 3 + 1))
  Fin.ofNat 28 (cond (Nat.beq (ob i) 0) s (cond (Nat.beq (ob i) 1) (4 + 4 * t + s) (16 + 4 * t + s)))

theorem perm_ok : ∀ (k : Key) (i : Fin 28), ob (perm k i) = ob i ∧ ∀ m : Fin 3,
    (kneg k m ^^ sneg (sn i) (m - k.1 : Fin 3).val) = sneg (sn (perm k i)) m ∧
    (ob i = 0 ∨ pl (m - k.1 : Fin 3).val (tn i) = pl m (tn (perm k i))) := by decide +kernel
theorem perm_inj : ∀ k : Key, Function.Injective (perm k) := by decide +kernel

theorem pt_apply (p : P4) (o k s : ℕ) (m : Fin 3) : pt p o k s m = sgR s m * zR p o (pl m k) * rR p o := by
  fin_cases m <;> rfl

theorem pl_lt (m k : ℕ) : pl m k < 3 := Nat.mod_lt _ (by norm_num)
theorem z0_eq (p : P4) : ∀ m < 3, zR p 0 m = 1 := by
  intro m hm
  interval_cases m
  · exact z00 p
  · exact z01 p
  · exact z02 p

/-- The symmetry maps permute the points of every configuration of the family. -/
theorem act (p : P4) (k : Key) (i : Fin 28) : symMap k (cf p i) = cf p (perm k i) := by
  obtain ⟨ho, h⟩ := perm_ok k i
  rw [symMap_apply, conf_eq, conf_eq, ho]
  ext m
  obtain ⟨h1, h2⟩ := h m
  have e : sgn (kneg k m) * sgR (sn i) (m - k.1 : Fin 3).val = sgR (sn (perm k i)) m := by
    unfold sgR sgn
    rw [← h1]
    cases kneg k m <;> cases sneg (sn i) (m - k.1 : Fin 3).val <;> simp
  have z : zR p (ob i) (pl (m - k.1 : Fin 3).val (tn i)) = zR p (ob i) (pl m (tn (perm k i))) := by
    rcases h2 with h2 | h2
    · rw [h2, z0_eq p _ (pl_lt _ _), z0_eq p _ (pl_lt _ _)]
    · rw [h2]
  rw [symFun_apply, pt_apply, pt_apply, ← e, ← z]
  ring

/-! ## Equivariant fields -/

theorem force_act (p : P4) (k : Key) (i : Fin 28) :
    symMap k (rowForce (cf p) i) = rowForce (cf p) (perm k i) := by
  let e := Equiv.ofBijective (perm k) ⟨perm_inj k, Finite.injective_iff_surjective.mp (perm_inj k)⟩
  have tr (x y : V) : symMap k (forceTerm x y) = forceTerm (symMap k x) (symMap k y) := by
    rw [forceTerm, forceTerm, map_smul, map_sub, map_smul, ← (symMap k).map_sub x y, (symMap k).norm_map,
      (symMap k).inner_map_map]
  calc
    _ = ∑ j, symMap k (forceTerm (cf p i) (cf p j)) := map_sum _ _ _
    _ = ∑ j, forceTerm (cf p (perm k i)) (cf p (e j)) :=
      sum_congr rfl fun j _ => by rw [tr, act, act]; rfl
    _ = _ := e.sum_comp fun j => forceTerm (cf p (perm k i)) (cf p j)

theorem field_reaches : ∀ i : Fin 28, ∃ (k : Key) (r : Fin 28), (r = 0 ∨ r = 4 ∨ r = 16) ∧ perm k r = i := by decide +kernel

theorem cf0 (p : P4) (m : Fin 3) : cf p 0 m = rR p 0 := by
  rw [conf_eq]
  fin_cases m
  · show 1 * zR p 0 0 * rR p 0 = _; rw [z00]; ring
  · show 1 * zR p 0 1 * rR p 0 = _; rw [z01]; ring
  · show 1 * zR p 0 2 * rR p 0 = _; rw [z02]; ring
theorem cf4 (p : P4) : cf p 4 0 = p 0 * rR p 1 ∧ cf p 4 1 = p 1 * rR p 1 ∧ cf p 4 2 = rR p 1 := by
  rw [conf_eq]
  refine ⟨?_, ?_, ?_⟩
  · show 1 * zR p 1 0 * rR p 1 = _; rw [z10]; ring
  · show 1 * zR p 1 1 * rR p 1 = _; rw [z11]; ring
  · show 1 * zR p 1 2 * rR p 1 = _; rw [z12]; ring
theorem cf16 (p : P4) : cf p 16 0 = p 2 * rR p 2 ∧ cf p 16 1 = rR p 2 ∧ cf p 16 2 = p 3 * rR p 2 := by
  rw [conf_eq]
  refine ⟨?_, ?_, ?_⟩
  · show 1 * zR p 2 0 * rR p 2 = _; rw [z20]; ring
  · show 1 * zR p 2 1 * rR p 2 = _; rw [z21]; ring
  · show 1 * zR p 2 2 * rR p 2 = _; rw [z22]; ring

/-- An equivariant tangent field that is radial in the charts of the points 4 and 16 vanishes. -/
theorem field_zero (p : P4) (W : Fin 28 → V) (equ : ∀ k i, symMap k (W i) = W (perm k i))
    (tan : ∀ i, ⟪cf p i, W i⟫ = 0) (h40 : W 4 0 = p 0 * W 4 2) (h41 : W 4 1 = p 1 * W 4 2)
    (h60 : W 16 0 = p 2 * W 16 1) (h62 : W 16 2 = p 3 * W 16 1) : ∀ i, W i = 0 := by
  have r0 := (rR_pos p (show 0 < 3 by norm_num)).ne'
  have r1 := (rR_pos p (show 1 < 3 by norm_num)).ne'
  have r2 := (rR_pos p (show 2 < 3 by norm_num)).ne'
  have turn := equ (1, false, false) 0
  rw [show perm (1, false, false) 0 = 0 by decide +kernel, symMap_apply] at turn
  have t0 : W 0 2 = W 0 0 := by
    have e : 1 * W 0 2 = W 0 0 := congrArg (fun v : V => v 0) turn
    rwa [one_mul] at e
  have t1 : W 0 0 = W 0 1 := by
    have e : 1 * W 0 0 = W 0 1 := congrArg (fun v : V => v 1) turn
    rwa [one_mul] at e
  have x0 := tan 0
  have x4 := tan 4
  have x6 := tan 16
  rw [inner_xyz, cf0, cf0, cf0, t0, ← t1] at x0
  rw [inner_xyz, (cf4 p).1, (cf4 p).2.1, (cf4 p).2.2, h40, h41] at x4
  rw [inner_xyz, (cf16 p).1, (cf16 p).2.1, (cf16 p).2.2, h60, h62] at x6
  have y0 : W 0 0 = 0 := by
    have : rR p 0 * W 0 0 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left r0
  have y4 : W 4 2 = 0 := by
    have : rR p 1 * ((p 0 ^ 2 + p 1 ^ 2 + 1) * W 4 2) = 0 := by linear_combination x4
    exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left r1)).resolve_left (by positivity)
  have y6 : W 16 1 = 0 := by
    have : rR p 2 * ((p 2 ^ 2 + p 3 ^ 2 + 1) * W 16 1) = 0 := by linear_combination x6
    exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left r2)).resolve_left (by positivity)
  have n0 : W 0 = 0 := ext3 y0 (t1 ▸ y0) (t0.trans y0)
  have n4 : W 4 = 0 := ext3 (by rw [h40, y4, mul_zero]; rfl) (by rw [h41, y4, mul_zero]; rfl) y4
  have n6 : W 16 = 0 := ext3 (by rw [h60, y6, mul_zero]; rfl) y6 (by rw [h62, y6, mul_zero]; rfl)
  intro i
  obtain ⟨k, r, hr, e⟩ := field_reaches i
  rw [← e, ← equ k r]
  have h : W r = 0 := by rcases hr with rfl | rfl | rfl <;> assumption
  rw [h, map_zero]

end
end T28.Ref
