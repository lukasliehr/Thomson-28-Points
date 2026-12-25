import T28.OnePieceF

/-! # Soundness of the kernel test of a piece -/
noncomputable section
namespace T28.One
open Finset T28.Face T28.Face.K T28.One.K CaseGeometry

theorem val_real {m n e D K : ℕ} {d : ℕ} (hD : (∑ i ∈ range 28, fld d i) = D) (h : valOK m n e d K = true) :
    (10000000000 : ℝ) * (85504 * 2 ^ 54 + 16 * K) + (62831853072 * 2 ^ 34 * (28 * m + D) + 6209830860000 * 2 ^ 54) ≤
      10000000000 * (e + 16 * (52 * 2 ^ 63)) + 200000000 * gR * (3 * n * 2 ^ 28) := by
  have h := Nat.le_of_ble_eq_true h
  rw [sumN_eq, hD] at h
  simp only [Nat.add_eq, Nat.mul_eq] at h
  have h : ((10000000000 * (85504 * 18014398509481984 + 16 * K) + (62831853072 * 17179869184 * (28 * m + D) + 6209830860000 * 18014398509481984) : ℕ) : ℝ) ≤
      ((10000000000 * (e + 16 * (52 * 9223372036854775808)) + 200000000 * gR * (3 * n * 268435456) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h
  norm_num at h ⊢
  linarith

theorem final_real {gR n e W K Q F E p : ℝ} (hW : 0 ≤ W) (hp : p < 3.1415926536)
    (hv : (10000000000 : ℝ) * (85504 * 2 ^ 54 + 16 * K) + (62831853072 * 2 ^ 34 * W + 6209830860000 * 2 ^ 54) ≤
      10000000000 * (e + 16 * (52 * 2 ^ 63)) + 200000000 * gR * (3 * n * 2 ^ 28))
    (hF : F = (52 * 2 ^ 63 - K) / 2 ^ 50 - 19968)
    (hB : e / 2 ^ 54 - 2 ^ 16 + 3 * n / 2 ^ 26 * (2 * Q) + F - 2 * p * (W / 2 ^ 20) ≤ 2 * E) (hE : E < 310.491543) :
    3 * n * (Q - gR / 100) < 0 := by
  have hpw : 2 * p * (W / 2 ^ 20) ≤ 6.2831853072 * (W / 2 ^ 20) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  subst hF
  have e1 : 3 * n / 2 ^ 26 * (2 * Q) = 6 * (n * Q) / 2 ^ 26 := by ring
  rw [e1] at hB
  have e2 : 3 * n * (Q - gR / 100) = 3 * (n * Q) - 3 * (gR * n) / 100 := by ring
  rw [e2]
  have e3 : 200000000 * gR * (3 * n * 2 ^ 28) = 600000000 * 2 ^ 28 * (gR * n) := by ring
  rw [e3] at hv
  generalize n * Q = q at *
  generalize gR * n = g at *
  norm_num at *
  linarith

/-- **A certificate that passes the kernel test gives the bound of its piece.** -/
theorem piece_sound : PieceTheorem := by
  intro kn R t P hR hP Y hY A σ fit cl
  obtain ⟨h07, h11, h15, -, h19, h23, h24a, h24c⟩ := kn
  have rf := rowK_sound hR
  obtain ⟨w, X, hw, pf⟩ := pieceB_sound rf.l1 rf.l2 hP
  have c := mkCtx hw rf pf fit cl
  have inj : Set.InjOn (Tt R σ.symm) (range 52 : Set ℕ) := fun i hi j hj h => c.Tt_inj (by simpa using hi) (by simpa using hj) h
  obtain ⟨f, hf⟩ : ∃ f : Finset Label → ℝ, ∀ i < 52, f (Tt R σ.symm i) = bd (kk R P i) :=
    ⟨fun s => bd (kk R P (Function.invFunOn (Tt R σ.symm) (range 52 : Set ℕ) s)), fun i hi => congrArg (fun k => bd (kk R P k)) (inj.leftInvOn_invFunOn (by simpa using hi))⟩
  have ok := c.ok h07 h15 h19 hY hf
  have un := hY.1.2
  have E := e0_sound (Y := fun i => Y (σ i)) (fun i => un _) pf.deg pf.len pf.con
  have re : (∑ i, ∑ j, if i ≠ j then ser leg2 (Hs P.h i j) (product (fun i => Y (σ i)) i j) else 0) =
      ∑ i, ∑ j, if i ≠ j then ser leg2 ((mkC R P w X σ.symm f).H i j) (product Y i j) else 0 := by
    symm
    refine (Equiv.sum_comp σ _).symm.trans (sum_congr rfl fun i _ => (Equiv.sum_comp σ _).symm.trans (sum_congr rfl fun j _ => ?_))
    show (if σ i ≠ σ j then ser leg2 (Hs P.h (σ.symm (σ i)) (σ.symm (σ j))) (product Y (σ i) (σ j)) else 0) =
      if i ≠ j then ser leg2 (Hs P.h i j) (product Y (σ i) (σ j)) else 0
    rw [σ.symm_apply_apply, σ.symm_apply_apply]
    by_cases h : i = j
    · rw [if_neg (not_not.mpr h), if_neg (not_not.mpr (congrArg σ h))]
    · rw [if_pos h, if_pos fun g => h (σ.injective g)]
  rw [re] at E
  have HB := hull_bound_opp tabs h07 h15 h19 hY A ok h11 h23 h24a h24c E
  -- faces
  have Fs : ∑ s ∈ A.tiles, (mkC R P w X σ.symm f).f s = (52 * 2 ^ 63 - (∑ i ∈ range 52, kk R P i : ℕ)) / 2 ^ 50 - 19968 := by
    have : ∑ i ∈ range 52, bd (kk R P i) = ∑ s ∈ A.tiles, (mkC R P w X σ.symm f).f s :=
      sum_bij (fun i _ => Tt R σ.symm i) (fun i hi => c.tile h15 hY (mem_range.mp hi)) (fun i hi j hj h => c.Tt_inj (mem_range.mp hi) (mem_range.mp hj) h)
        (fun s hs => by obtain ⟨i, hi, h⟩ := c.cover hs; exact ⟨i, mem_range.mpr hi, h⟩) (fun i hi => (hf i (mem_range.mp hi)).symm)
    rw [← this]
    unfold bd
    rw [sum_sub_distrib, ← sum_div, sum_sub_distrib]
    simp only [sum_const, card_range, nsmul_eq_mul]
    push_cast
    norm_num
  -- angles
  have An : ∑ v, (mkC R P w X σ.symm f).w v = (28 * P.m + (∑ i ∈ range 28, fld P.d i : ℕ)) / 2 ^ 20 := by
    have s : ∑ v : Label, (fld P.d v.val : ℝ) = ∑ i ∈ range 28, (fld P.d i : ℝ) := Fin.sum_univ_eq_sum_range (fun i => (fld P.d i : ℝ)) 28
    show ∑ v : Label, ((P.m : ℝ) / 2 ^ 20 + (fld P.d (σ.symm v).val : ℝ) / 2 ^ 20) = _
    rw [sum_add_distrib, Equiv.sum_comp σ.symm fun v : Label => (fld P.d v.val : ℝ) / 2 ^ 20, ← sum_div, ← sum_div, s]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [Fs, An] at HB
  clear hw
  have W0 : (0 : ℝ) ≤ 28 * P.m + (∑ i ∈ range 28, fld P.d i : ℕ) := add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  exact final_real W0 (lt_trans Real.pi_lt_d20 (by norm_num)) (val_real rfl pf.val) rfl HB (h07 Y hY).1
end T28.One
#print axioms T28.One.piece_sound
