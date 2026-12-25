import T28.RefSym

/-! The critical configuration is stationary: the variation of the four parameters that follows the forces is the
force field itself, by equivariance. -/

namespace T28.Ref
open Finset Filter
open scoped RealInnerProductSpace Topology
noncomputable section

/-- The parameters on a line. -/
def lineP (p e : P4) (t : ℝ) : P4 := fun k => p k + t * e k

theorem line_deriv (p e : P4) (k : Fin 4) : HasDerivAt (fun t => lineP p e t k) (e k) 0 :=
  (((hasDerivAt_id' (0:ℝ)).mul_const (e k)).const_add (p k)).congr_deriv (one_mul _)

theorem line_zero (p e : P4) : lineP p e 0 = p := by funext k; simp [lineP]

theorem z_diff (p e : P4) : ∀ o < 3, ∀ m < 3, DifferentiableAt ℝ (fun t => zR (lineP p e t) o m) 0 := by
  intro o ho m hm
  have l (k : Fin 4) := (line_deriv p e k).differentiableAt
  interval_cases o <;> interval_cases m <;> simp only [z00, z01, z02, z10, z11, z12, z20, z21, z22] <;>
    first | exact differentiableAt_const _ | exact l _

theorem r_diff (p e : P4) {o : ℕ} (ho : o < 3) : DifferentiableAt ℝ (fun t => rR (lineP p e t) o) 0 := by
  simp only [rR_eq]
  have q := z_pos (lineP p e 0) o ho
  exact ((((z_diff p e o ho 0 (by norm_num)).pow 2).add ((z_diff p e o ho 1 (by norm_num)).pow 2)).add
    ((z_diff p e o ho 2 (by norm_num)).pow 2)).sqrt q.ne' |>.inv (Real.sqrt_pos.mpr q).ne'

theorem conf_diff (p e : P4) (i : Fin 28) : DifferentiableAt ℝ (fun t => cf (lineP p e t) i) 0 := by
  apply (differentiableAt_piLp 2).mpr
  intro m
  simp only [conf_eq, pt_apply]
  have ho := ob_lt i i.isLt
  exact ((z_diff p e _ ho _ (pl_lt _ _)).const_mul _).mul (r_diff p e ho)

theorem _root_.T28.Critical.stationary {a b c d : ℝ} (hc : Critical a b c d) : stationary (conf a b c d) := by
  have had : admissible (cf (P a b c d)) := hc.admissible
  change T28.stationary (cf (P a b c d))
  obtain ⟨hq, g0, g1, g2, g3⟩ := critical_P.mp hc
  generalize P a b c d = p at *
  let A := rowForce (cf p)
  let e : P4 := ![(A 4 0 - p 0 * A 4 2) / rR p 1, (A 4 1 - p 1 * A 4 2) / rR p 1, (A 16 0 - p 2 * A 16 1) / rR p 2,
    (A 16 2 - p 3 * A 16 1) / rR p 2]
  let Z : ℝ → Config := fun t => cf (lineP p e t)
  have zz : Z 0 = cf p := by simp only [Z, line_zero]
  have hD : ∀ i, ∃ v, HasDerivAt (fun t => Z t i) v 0 := fun i => ⟨_, (conf_diff p e i).hasDerivAt⟩
  choose D hd using hD
  have ht (i : Fin 28) : ⟪Z 0 i, D i⟫ = 0 := by
    have eq1 : (fun t => ‖Z t i‖ ^ 2) = fun _ : ℝ => (1:ℝ) := by
      funext t; simp only [Z, conf_unit, one_pow]
    have h := (hd i).norm_sq
    rw [eq1] at h
    have := h.unique (hasDerivAt_const (0:ℝ) (1:ℝ))
    linarith
  have vel (k : Key) (i : Fin 28) : symMap k (D i) = D (perm k i) := by
    have hm : HasDerivAt (fun t => symMap k (Z t i)) (symMap k (D i)) 0 :=
      (symMap k).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hd i)
    have e' : (fun t => symMap k (Z t i)) = (fun t => Z t (perm k i)) := funext fun t => act _ k i
    rw [e'] at hm
    exact hm.unique (hd _)
  have ds (i : Fin 28) (k : Fin 3) : HasDerivAt (fun t => Z t i k) (D i k) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := fun w : V => w k) (l' := PiLp.proj 2 (fun _ : Fin 3 => ℝ) k)
      (f := fun t => Z t i) (f' := D i) 0 (PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := 2) (Z 0 i) k) (hd i)
  have l0 (o : ℕ) : rR (lineP p e 0) o = rR p o := by rw [line_zero]
  have l1 (k : Fin 4) : lineP p e 0 k = p k := by rw [line_zero]
  -- the velocities in the charts of the points 4 and 16
  have chart {i : Fin 28} {m n : Fin 3} {k : Fin 4} {o : ℕ} (hm : ∀ q, cf q i m = q k * rR q o) (hn : ∀ q, cf q i n = rR q o) :
      D i m = e k * rR p o + p k * D i n := by
    have h1 : HasDerivAt (fun t => rR (lineP p e t) o) (D i n) 0 := by
      have := ds i n; simp only [Z, hn] at this; exact this
    have h2 := (line_deriv p e k).fun_mul h1
    rw [l0, l1] at h2
    have h3 := ds i m
    simp only [Z, hm] at h3
    exact h3.unique h2
  have r1 := (rR_pos p (show 1 < 3 by norm_num)).ne'
  have r2 := (rR_pos p (show 2 < 3 by norm_num)).ne'
  have c0 := chart (i := 4) (m := 0) (n := 2) (k := 0) (o := 1) (fun q => (cf4 q).1) (fun q => (cf4 q).2.2)
  have c1 := chart (i := 4) (m := 1) (n := 2) (k := 1) (o := 1) (fun q => (cf4 q).2.1) (fun q => (cf4 q).2.2)
  have c2 := chart (i := 16) (m := 0) (n := 1) (k := 2) (o := 2) (fun q => (cf16 q).1) (fun q => (cf16 q).2.1)
  have c3 := chart (i := 16) (m := 2) (n := 1) (k := 3) (o := 2) (fun q => (cf16 q).2.2) (fun q => (cf16 q).2.1)
  have e0 : e 0 * rR p 1 = A 4 0 - p 0 * A 4 2 := div_mul_cancel₀ _ r1
  have e1 : e 1 * rR p 1 = A 4 1 - p 1 * A 4 2 := div_mul_cancel₀ _ r1
  have e2 : e 2 * rR p 2 = A 16 0 - p 2 * A 16 1 := div_mul_cancel₀ _ r2
  have e3 : e 3 * rR p 2 = A 16 2 - p 3 * A 16 1 := div_mul_cancel₀ _ r2
  rw [e0] at c0
  rw [e1] at c1
  rw [e2] at c2
  rw [e3] at c3
  have wz := field_zero p (fun i => D i - A i)
    (fun k i => by
      show symMap k (D i - A i) = D (perm k i) - A (perm k i)
      rw [map_sub, vel]; exact congrArg _ (force_act p k i))
    (fun i => by
      show ⟪cf p i, D i - rowForce (cf p) i⟫ = 0
      rw [inner_sub_right, rowForce_tangent had, sub_zero]; simpa only [zz] using ht i)
    (show D 4 0 - A 4 0 = p 0 * (D 4 2 - A 4 2) by rw [c0]; ring)
    (show D 4 1 - A 4 1 = p 1 * (D 4 2 - A 4 2) by rw [c1]; ring)
    (show D 16 0 - A 16 0 = p 2 * (D 16 1 - A 16 1) by rw [c2]; ring)
    (show D 16 2 - A 16 2 = p 3 * (D 16 1 - A 16 1) by rw [c3]; ring)
  have hDA : D = A := funext fun i => sub_eq_zero.mp (wz i)
  have hE := hasDerivAt_energy (Z := Z) (s := 0) (D := D) (zz.symm ▸ had) hd ht
  have hF : HasDerivAt (fun t => energy (Z t)) 0 0 := by
    have w := ((wide hq).smooth (lineP p e) e 0 (line_zero p e) (line_deriv p e)).1
    rw [g0, g1, g2, g3, zero_mul, zero_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero] at w
    have e' : (fun t => energy (Z t)) = fun t => (E (lineP p e t)).v := funext fun t => F_eq _
    rw [e']; exact w
  have sum0 : ∑ i, ⟪A i, A i⟫ = 0 := by
    have e' := hE.unique hF
    simpa only [zz, hDA, A] using e'
  intro i
  exact inner_self_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun i _ => real_inner_self_nonneg).mp sum0 i (mem_univ i))

end
end T28.Ref
