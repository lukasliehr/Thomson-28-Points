import T28.RefCertP3
import Mathlib.Algebra.Order.Chebyshev

/-! Positivity of the sum of the pair polynomials from the kernel checks. -/

namespace T28.Ref.Cert
open Finset CAP.PSD
open scoped RealInnerProductSpace

theorem sqs_nonneg (w z n r : ℕ) (m : List ℝ) : 0 ≤ sqs (ringAr ℝ) w z n r m := by
  rw [sqs_eq]; exact sum_nonneg fun _ _ => sq_nonneg _

theorem pairSum_nonneg {f : Fin 28 → Fin 28 → ℝ} (h : ∀ i j, 0 ≤ f i j) : 0 ≤ pairSum f :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => by split <;> [exact h i j; exact le_rfl]

variable {D : Dat} {P : Params}

theorem cutM_eq (hn : P.n = 252) (hw : D.W = ⟨P.w, P.a⟩) (a b k : ℕ) : cutM D a b k = cutG P D.rows a b k := by
  unfold cutM cutG offM; rw [hw, hn]

theorem matrix_nonneg {cols : ℕ} (hn : P.n = 252) (hw : D.W = ⟨P.w, P.a⟩) (h : check P D.rows cols = true) (u : Fin 28 → V3 ℝ) :
    0 ≤ pairSum (fun i j => quad (ringAr ℝ) D.W (prD D i j).k (m9 (u j)) (m9 (u i)) 0) + ∑ i : Fin 28, tri (ringAr ℝ) D.W (diD D i) (m9 (u i)) 0 := by
  have q := psd_sum h hn fun i => fn (u i)
  refine le_trans q (le_of_eq (congrArg₂ _ (pairSum_congr fun i j hij => ?_) (sum_congr rfl fun i _ => ?_)))
  · rw [quad_sum]
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
    have ha := mem_range.mp ha
    have hb := mem_range.mp hb
    have hij := Fin.lt_def.mp hij
    have hj := j.isLt
    have e : dec D.W.w D.W.a ((prD D i j).k a) b = dataEntry P D.rows (9 * i + a) (9 * j + b) := by
      change dec D.W.w D.W.a (cutM D (9 * i + a) (9 * j) 9) b = _
      rw [cutM_eq hn hw, hw]
      exact dec_cut (a := 9 * i + a) (b := 9 * j) (k := 9) (t := b) h hb (by omega) (by rw [hn]; omega)
    rw [e, add_comm (9 * (i : ℕ)), add_comm (9 * (j : ℕ))]
  · rw [tri_sum]
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
    have ha := mem_range.mp ha
    have hb := mem_range.mp hb
    have hi := i.isLt
    have e : dec D.W.w D.W.a (diD D i a) b = dataEntry P D.rows (9 * i + a) (9 * i + a + b) := by
      change dec D.W.w D.W.a (cutM D (9 * i + a) (9 * i + a) (9 - a)) b = _
      rw [cutM_eq hn hw, hw]
      exact dec_cut (a := 9 * i + a) (b := 9 * i + a) (k := 9 - a) (t := b) h hb le_rfl (by rw [hn]; omega)
    rw [e, add_comm (9 * (i : ℕ)), add_right_comm]

/-- The sum of the gauge terms is small. -/
theorem gauge_small {x : Fin 28 → V3 ℤ} {X d : Config} (c : ∀ i, Close (x i) (X i)) (g : Gauge X d) :
    let C := fun i : Fin 28 => cross3 (ringAr ℝ) (cst3 (ringAr ℝ) (x i)) (v3 (d i))
    (∑ i, (C i).x) ^ 2 + (∑ i, (C i).y) ^ 2 + (∑ i, (C i).z) ^ 2 ≤ 252 * mass d := by
  intro C
  have sq : (∑ i, l1 (v3 (d i))) ^ 2 ≤ 84 * mass d := by
    have a := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => l1 (v3 (d i)))
    rw [card_univ, Fintype.card_fin] at a
    have b : ∑ i, l1 (v3 (d i)) ^ 2 ≤ 3 * mass d := by
      rw [mass, mul_sum]
      exact sum_le_sum fun i _ => by rw [← nn_v3]; exact l1_sq _
    push_cast at a
    linarith
  have s0 : 0 ≤ ∑ i, l1 (v3 (d i)) := sum_nonneg fun i _ => l1_nonneg _
  have key : ∀ f : Fin 28 → ℝ, (∀ i, |f i| ≤ l1 (v3 (d i))) → (∑ i, f i) ^ 2 ≤ 84 * mass d := by
    intro f hf
    refine le_trans ?_ sq
    rw [← sq_abs (∑ i, f i)]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hf i)) 2
  have two : ∀ {a b p q r : ℝ}, |a| ≤ 1 → |b| ≤ 1 → |a * p - b * q| ≤ |p| + |q| := by
    intro a b p q _ ha hb
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul_of_nonneg_right ha (abs_nonneg p)
    have := mul_le_mul_of_nonneg_right hb (abs_nonneg q)
    linarith
  have ex : ∑ i, (C i).x = -∑ i, ((2 ^ 34 * X i 1 - (x i).y) * d i 2 - (2 ^ 34 * X i 2 - (x i).z) * d i 1) := by
    have := g 2 1
    rw [← sub_eq_zero, ← sum_sub_distrib] at this
    rw [← sum_neg_distrib, ← sub_eq_zero, ← sum_sub_distrib]
    rw [show (0 : ℝ) = 2 ^ 34 * 0 by ring, ← this, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [C, cross3, cst3, v3, ar_sub, ar_mul, ar_int]
    ring
  have ey : ∑ i, (C i).y = -∑ i, ((2 ^ 34 * X i 2 - (x i).z) * d i 0 - (2 ^ 34 * X i 0 - (x i).x) * d i 2) := by
    have := g 0 2
    rw [← sub_eq_zero, ← sum_sub_distrib] at this
    rw [← sum_neg_distrib, ← sub_eq_zero, ← sum_sub_distrib]
    rw [show (0 : ℝ) = 2 ^ 34 * 0 by ring, ← this, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [C, cross3, cst3, v3, ar_sub, ar_mul, ar_int]
    ring
  have ez : ∑ i, (C i).z = -∑ i, ((2 ^ 34 * X i 0 - (x i).x) * d i 1 - (2 ^ 34 * X i 1 - (x i).y) * d i 0) := by
    have := g 1 0
    rw [← sub_eq_zero, ← sum_sub_distrib] at this
    rw [← sum_neg_distrib, ← sub_eq_zero, ← sum_sub_distrib]
    rw [show (0 : ℝ) = 2 ^ 34 * 0 by ring, ← this, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [C, cross3, cst3, v3, ar_sub, ar_mul, ar_int]
    ring
  rw [ex, ey, ez, neg_sq, neg_sq, neg_sq]
  have b1 := key _ fun i => (two (r := 0) (p := d i 2) (q := d i 1) (c i).2.1 (c i).2.2).trans (by
    change _ ≤ |d i 0| + |d i 1| + |d i 2|; have := abs_nonneg (d i 0); linarith)
  have b2 := key _ fun i => (two (r := 0) (p := d i 0) (q := d i 2) (c i).2.2 (c i).1).trans (by
    change _ ≤ |d i 0| + |d i 1| + |d i 2|; have := abs_nonneg (d i 1); linarith)
  have b3 := key _ fun i => (two (r := 0) (p := d i 1) (q := d i 0) (c i).1 (c i).2.1).trans (by
    change _ ≤ |d i 0| + |d i 1| + |d i 2|; have := abs_nonneg (d i 2); linarith)
  linarith

/-- **Positivity** from the kernel checks. -/
theorem pos_ok {cols : ℕ} (hD : D.Ok) (hn : P.n = 252) (hw : D.W = ⟨P.w, P.a⟩) (hm : ∀ i j : Fin 28, i < j → mixOk D i j = true) (ho : ∀ i : Fin 28, oneOk D i = true) (hp : check P D.rows cols = true)
    {X : Config} (hX : ∀ i, ‖X i‖ = 1) (hc : ∀ i : Fin 28, Close (xP i) (X i)) {R2 : ℝ} {hi : Fin 28 → Fin 28 → ℝ}
    (wi : ∀ i j : Fin 28, i < j → WinC (prD D i j).c (hi i j) ‖X i - X j‖) (h2 : R2 ≤ 1 / 4) (hR : R2 * 2 ^ 16 ≤ D.R2) (hl : 1100 ≤ D.la) :
    PosOK X (wf D) R2 hi := by
  intro d hd hg m0 mR hw9
  have id := identity D fun i => v3 (d i)
  have wm : ∑ i, nn (v3 (d i)) = mass d := sum_congr rfl fun i _ => nn_v3 _
  have w1 : ∀ i, ‖d i‖ ^ 2 ≤ mass d := fun i => single_le_sum (f := fun i => ‖d i‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have w3 : ∀ i, 3 * nn (v3 (d i)) ≤ 1 := fun i => by rw [nn_v3]; linarith [w1 i]
  have rl : ∀ i : Fin 28, |relP (ringAr ℝ) (ptD D i).x (v3 (d i))| ≤ 2 * l1 (v3 (d i)) := fun i => rel_le (hc i) (hX i) (hd i)
  have gs := gauge_small (x := fun i => (ptD D i).x) hc hg
  have mn := matrix_nonneg hn hw hp fun i => v3 (d i)
  have b1 := pairSum_le (f := fun i j => -(1077 * 2 ^ 144 * (nn (v3 (d i)) + nn (v3 (d j)))))
    (g := fun i j => hP (ringAr ℝ) D.W (ptD D i) (ptD D j) (prD D i j) (v3 (d i)) (v3 (d j))) fun i j hij =>
      (abs_le.mp (mix_le hD (hm i j hij) (by linarith [w3 i, w3 j]))).1
  have b2 := sum_le_sum (s := univ) (f := fun i : Fin 28 => -(101 * 2 ^ 144 * nn (v3 (d i))))
    (g := fun i : Fin 28 => onP (ringAr ℝ) D.W D.R2 D.la (ptD D) (prD D) (diD D) i (v3 (d i))) fun i _ =>
      (abs_le.mp (one_le hD (ho i) (by linarith [w3 i, nn_nonneg (v3 (d i))]))).1
  have b3 := pairSum_nonneg fun i j => sqs_nonneg 44 (prD D i j).y 27 9 (m9 (v3 (d i)) ++ (m9 (v3 (d j)) ++ p9 (v3 (d i)) (v3 (d j))))
  have b4 := pairSum_le (f := fun i j => -(6 * 2 ^ 43 * (nn (v3 (d i)) + nn (v3 (d j)))))
    (g := fun i j => relP (ringAr ℝ) (ptD D i).x (v3 (d i)) * dots (ringAr ℝ) 44 44 (prD D i j).y (p9 (v3 (d i)) (v3 (d j))) 243
            + relP (ringAr ℝ) (ptD D j).x (v3 (d j)) * dots (ringAr ℝ) 44 44 (prD D i j).y (p9 (v3 (d i)) (v3 (d j))) 252) fun i j _ => by
      have li := l1_le_one (w3 i)
      have lj := l1_le_one (w3 j)
      have zi := l1_nonneg (v3 (d i))
      have zj := l1_nonneg (v3 (d j))
      have si := l1_sq (v3 (d i))
      have sj := l1_sq (v3 (d j))
      have c1 := mul_le_mul (rl i) (dots_p9 (prD D i j).y 243 (v3 (d i)) (v3 (d j))) (abs_nonneg _) (by positivity)
      have c2 := mul_le_mul (rl j) (dots_p9 (prD D i j).y 252 (v3 (d i)) (v3 (d j))) (abs_nonneg _) (by positivity)
      rw [← abs_mul] at c1 c2
      have c1 := (abs_le.mp c1).1
      have c2 := (abs_le.mp c2).1
      have e1 : 2 * l1 (v3 (d i)) * (2 ^ 43 * (l1 (v3 (d i)) * l1 (v3 (d j)))) ≤ 6 * 2 ^ 43 * nn (v3 (d i)) := by
        have : l1 (v3 (d i)) ^ 2 * l1 (v3 (d j)) ≤ l1 (v3 (d i)) ^ 2 * 1 := mul_le_mul_of_nonneg_left lj (sq_nonneg _)
        linarith
      have e2 : 2 * l1 (v3 (d j)) * (2 ^ 43 * (l1 (v3 (d i)) * l1 (v3 (d j)))) ≤ 6 * 2 ^ 43 * nn (v3 (d j)) := by
        have : l1 (v3 (d j)) ^ 2 * l1 (v3 (d i)) ≤ l1 (v3 (d j)) ^ 2 * 1 := mul_le_mul_of_nonneg_left li (sq_nonneg _)
        linarith
      linarith
  have b9 : 0 ≤ pairSum fun i j => winP (ringAr ℝ) (prD D i j).c (ptD D i).x (ptD D j).x (v3 (d i)) (v3 (d j)) *
      sigP (ringAr ℝ) (prD D i j).y (v3 (d i)) (v3 (d j)) := by
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    split
    · rename_i hij
      have par := parallelogram_law_with_norm ℝ (d i) (d j)
      have hs : ‖d i - d j‖ ≤ 1 := by nlinarith [sq_nonneg ‖d i + d j‖, w1 i, w1 j, norm_nonneg (d i - d j)]
      exact mul_nonneg (win_nonneg (hc i) (hc j) hs (wi i j hij) (hw9 i j hij)) (sigP_nonneg ..)
    · exact le_rfl
  have b5 : ∑ i : Fin 28, relP (ringAr ℝ) (ptD D i).x (v3 (d i)) ^ 2 ≤ 12 * mass d := by
    rw [← wm, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← sq_abs]
    have := pow_le_pow_left₀ (abs_nonneg _) (rl i) 2
    linarith [l1_sq (v3 (d i))]
  have n0 : 0 ≤ ∑ i : Fin 28, nuP (ringAr ℝ) (ptD D i).u (v3 (d i)) := sum_nonneg fun i _ => sqs_nonneg ..
  have b6 : 0 ≤ (∑ i : Fin 28, nuP (ringAr ℝ) (ptD D i).u (v3 (d i))) * (D.R2 - 2 ^ 16 * mass d) := mul_nonneg n0 (by linarith)
  have b7 := pairSum_le (f := fun i j => polP (ringAr ℝ) (prD D i j).b (ptD D i).x (ptD D j).x (v3 (d i)) (v3 (d j)) + (-2 ^ 156) * (nn (v3 (d i)) + nn (v3 (d j))))
    (g := fun i j => 2 ^ 171 * pol (wf D i j) ⟪X i - X j, d i - d j⟫ (‖d i - d j‖ ^ 2) (‖d i‖ ^ 2 + ‖d j‖ ^ 2 - ‖d i - d j‖ ^ 2 / 2)) fun i j _ => by
      have := pair_le (D := D) (d := d) (hc i) (hc j) (hX i) (hX j) (by linarith [w1 i, w1 j])
      rw [nn_v3, nn_v3]
      linarith
  have hl' : (1100 : ℝ) ≤ D.la := by exact_mod_cast hl
  have b8 : 1100 * mass d ≤ D.la * mass d := mul_le_mul_of_nonneg_right hl' m0.le
  have ones := pairSum_one fun i => nn (v3 (d i))
  rw [wm] at ones
  rw [pairSum_add, pairSum_mul, pairSum_mul, ones] at b7
  rw [show (fun i j : Fin 28 => -(1077 * 2 ^ 144 * (nn (v3 (d i)) + nn (v3 (d j))))) = fun i j => (-(1077 * 2 ^ 144)) * (nn (v3 (d i)) + nn (v3 (d j))) from
    by funext i j; ring, pairSum_mul, ones] at b1
  rw [show (fun i j : Fin 28 => -(6 * 2 ^ 43 * (nn (v3 (d i)) + nn (v3 (d j))))) = fun i j => (-(6 * 2 ^ 43)) * (nn (v3 (d i)) + nn (v3 (d j))) from
    by funext i j; ring, pairSum_mul, ones] at b4
  rw [show (fun i : Fin 28 => -(101 * 2 ^ 144 * nn (v3 (d i)))) = fun i => (-(101 * 2 ^ 144)) * nn (v3 (d i)) from by funext i; ring, ← mul_sum, wm] at b2
  simp only at id gs
  rw [wm] at id
  rw [id] at b7
  change _ ≤ 2 ^ 171 * polSum X (wf D) d at b7
  have fin : 0 < 2 ^ 171 * polSum X (wf D) d := by
    refine lt_of_lt_of_le ?_ b7
    linarith
  exact (mul_pos_iff_of_pos_left (by positivity)).mp fin

end T28.Ref.Cert
