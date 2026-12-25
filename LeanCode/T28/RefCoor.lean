import T28.RefCoorK
import T28.RefCertB
import T28.RefSym

/-! The rounded coordinates of the reference and the intervals for its chords. -/

namespace T28.Ref.Cert
open Finset CAP CAP.Interval
open scoped RealInnerProductSpace

theorem coor_ok : coorAll = true := by decide +kernel

theorem and_rec {f : ℕ → Bool} : ∀ {n : ℕ}, Nat.rec (motive := fun _ => Bool) true (fun i ih => ih && f i) n = true →
    ∀ i < n, f i = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, hi => by
    have h' : (Nat.rec (motive := fun _ => Bool) true (fun i ih => ih && f i) n && f n) = true := h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · exact and_rec h1 i h
    · exact h2

theorem dec_raw (k : ℕ) : ((dec 37 37 xT k : ℤ) : ℝ) = (raw k : ℝ) - 2 ^ 36 := by
  have e : dec 37 37 xT k = ((raw k : ℕ) : ℤ) - ((2 ^ 36 : ℕ) : ℤ) := by
    have : raw k &&& mask 37 = raw k := by
      rw [mask_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (show raw k < 2 ^ 37 from slot_lt _ _ _)]
    change ((Nat.land (raw k) (mask 37) : ℕ) : ℤ) - _ = _
    rw [show Nat.land (raw k) (mask 37) = raw k from this]
    rfl
  rw [e]; push_cast; ring

theorem near_sound {u : Ball} {x : ℝ} {n : ℕ} (hu : FEnc pr bi u x) (h : nearQ u n = true) :
    |2 ^ 34 * x - ((n : ℝ) - 2 ^ 36)| ≤ 1 := by
  rw [nearQ, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h3 : 1 ≤ n := Nat.le_of_ble_eq_true h3
  have hv : FEnc pr bi (ops.add u (ops.nat 4)) (x + (4 : ℕ)) := fadd_sound hu (fenc_nat 4)
  have a := gtQ_sound (by norm_num) h1 hv
  have b := ltQ_sound (by norm_num) h2 hv
  rw [div_lt_iff₀ (by norm_num)] at a
  rw [lt_div_iff₀ (by norm_num)] at b
  have e : ((Nat.sub n 1 : ℕ) : ℝ) = n - 1 := by rw [show Nat.sub n 1 = n - 1 from rfl, Nat.cast_sub h3]; simp
  rw [e] at a
  push_cast at a b
  rw [abs_le]
  constructor <;> linarith

/-- The rounded coordinates. -/
theorem coor_one {a b c d : ℝ} (h : Critical a b c d) (i : Fin 28) (m : Fin 3) (e : coorOk i m = true) :
    |2 ^ 34 * conf a b c d i m - ((raw (3 * i + m) : ℝ) - 2 ^ 36)| ≤ 1 := by
  unfold coorOk at e
  simp only [frcN_eq, frcB_eq] at e
  have he := h.near
  have z : FEnc pr bi (bz ops envNear (ob i) (pl m (tn i))).v (zR (P a b c d) (ob i) (pl m (tn i))) := (has_z he _ _).rel.v
  have r : FEnc pr bi (brad ops envNear (ob i)).v (rR (P a b c d) (ob i)) := (has_rad he (ob i)).rel.v
  have x := fmul_sound z r
  refine near_sound ?_ e
  change FEnc pr bi _ (cf (P a b c d) i m)
  rw [conf_eq, pt_apply]
  unfold sgR
  cases sneg (sn i) m
  · rw [cond_false, cond_false, one_mul]; exact x
  · rw [cond_true, cond_true, show -1 * zR (P a b c d) (ob i) (pl m (tn i)) * rR (P a b c d) (ob i) =
      -(zR (P a b c d) (ob i) (pl m (tn i)) * rR (P a b c d) (ob i)) by ring]
    exact negB_sound x

theorem coor {a b c d : ℝ} (h : Critical a b c d) (i : Fin 28) :
    |2 ^ 34 * conf a b c d i 0 - (xP i).x| ≤ 1 ∧ |2 ^ 34 * conf a b c d i 1 - (xP i).y| ≤ 1 ∧ |2 ^ 34 * conf a b c d i 2 - (xP i).z| ≤ 1 := by
  have c := and_rec (f := fun i => coorOk i 0 && coorOk i 1 && coorOk i 2) (n := 28) coor_ok i i.isLt
  simp only [Bool.and_eq_true] at c
  obtain ⟨⟨c1, c2⟩, c3⟩ := c
  have e0 : ((xP i).x : ℝ) = _ := dec_raw (3 * i)
  have e1 : ((xP i).y : ℝ) = _ := dec_raw (3 * i + 1)
  have e2 : ((xP i).z : ℝ) = _ := dec_raw (3 * i + 2)
  rw [e0, e1, e2]
  exact ⟨coor_one h i 0 c1, coor_one h i 1 c2, coor_one h i 2 c3⟩

theorem norm_xyz (v : V) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_xyz]; ring

theorem abs_coor {a₁ b₁ c₁ d₁ : ℝ} (h : Critical a₁ b₁ c₁ d₁) (i : Fin 28) (k : Fin 3) : |conf a₁ b₁ c₁ d₁ i k| ≤ 1 := by
  have n := norm_xyz (conf a₁ b₁ c₁ d₁ i)
  rw [h.unit i] at n
  rw [← sq_le_one_iff_abs_le_one]
  fin_cases k
  · show conf a₁ b₁ c₁ d₁ i 0 ^ 2 ≤ 1; nlinarith [sq_nonneg (conf a₁ b₁ c₁ d₁ i 1), sq_nonneg (conf a₁ b₁ c₁ d₁ i 2)]
  · show conf a₁ b₁ c₁ d₁ i 1 ^ 2 ≤ 1; nlinarith [sq_nonneg (conf a₁ b₁ c₁ d₁ i 0), sq_nonneg (conf a₁ b₁ c₁ d₁ i 2)]
  · show conf a₁ b₁ c₁ d₁ i 2 ^ 2 ≤ 1; nlinarith [sq_nonneg (conf a₁ b₁ c₁ d₁ i 1), sq_nonneg (conf a₁ b₁ c₁ d₁ i 0)]

private theorem sq_near {x y u v : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hu : |2 ^ 34 * x - u| ≤ 1) (hv : |2 ^ 34 * y - v| ≤ 1) :
    |2 ^ 68 * (x - y) ^ 2 - (u - v) ^ 2| ≤ 2 ^ 38 := by
  have a : |2 ^ 34 * (x - y) - (u - v)| ≤ 2 := by
    rw [show 2 ^ 34 * (x - y) - (u - v) = (2 ^ 34 * x - u) - (2 ^ 34 * y - v) by ring]
    exact (abs_sub _ _).trans (by linarith)
  have b : |2 ^ 34 * (x - y) + (u - v)| ≤ 2 ^ 36 + 2 := by
    rw [show 2 ^ 34 * (x - y) + (u - v) = 2 ^ 35 * x + -(2 ^ 35 * y) + -(2 ^ 34 * (x - y) - (u - v)) by ring]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_neg, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2 ^ 35)]
    linarith
  rw [show 2 ^ 68 * (x - y) ^ 2 - (u - v) ^ 2 = (2 ^ 34 * (x - y) - (u - v)) * (2 ^ 34 * (x - y) + (u - v)) by ring, abs_mul]
  calc _ ≤ 2 * (2 ^ 36 + 2 : ℝ) := mul_le_mul a b (abs_nonneg _) (by norm_num)
    _ ≤ 2 ^ 38 := by norm_num

/-- The interval of a chord. -/
theorem chord_in {a₁ b₁ c₁ d₁ : ℝ} (h : Critical a₁ b₁ c₁ d₁) {i j : Fin 28} (c : chordOk i j = true) :
    (sN (cls i j) : ℝ) < 2 ^ 20 * chord (conf a₁ b₁ c₁ d₁) i j ∧ 2 ^ 20 * chord (conf a₁ b₁ c₁ d₁) i j < sN (cls i j) + 2 := by
  unfold chordOk at c
  rw [frcN_eq, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at c
  generalize sN (cls i j) = S at c ⊢
  obtain ⟨c1, c2⟩ := c
  have e : ((sqd i j : ℤ) : ℝ) = ((xP i).x - (xP j).x : ℝ) ^ 2 + ((xP i).y - (xP j).y) ^ 2 + ((xP i).z - (xP j).z) ^ 2 := by
    have : sqd i j = ((xP i).x - (xP j).x) ^ 2 + ((xP i).y - (xP j).y) ^ 2 + ((xP i).z - (xP j).z) ^ 2 := by
      rw [sq, sq, sq]; rfl
    rw [this]; push_cast; ring
  have c1' : (S : ℝ) ^ 2 * 2 ^ 28 + 2 ^ 40 ≤ sqd i j := by
    have : (((S ^ 2 * 268435456 : ℕ) : ℤ) + 1099511627776 : ℤ) ≤ sqd i j := c1
    have : ((((S ^ 2 * 268435456 : ℕ) : ℤ) + 1099511627776 : ℤ) : ℝ) ≤ sqd i j := by exact_mod_cast this
    push_cast at this; linarith
  have c2' : (sqd i j : ℝ) + 2 ^ 40 ≤ (S + 2 : ℝ) ^ 2 * 2 ^ 28 := by
    have : (sqd i j + 1099511627776 : ℤ) ≤ (((S + 2) ^ 2 * 268435456 : ℕ) : ℤ) := c2
    have : ((sqd i j + 1099511627776 : ℤ) : ℝ) ≤ (((S + 2) ^ 2 * 268435456 : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at this; linarith
  obtain ⟨i0, i1, i2⟩ := coor h i
  obtain ⟨j0, j1, j2⟩ := coor h j
  have n := norm_xyz (conf a₁ b₁ c₁ d₁ i - conf a₁ b₁ c₁ d₁ j)
  simp only [PiLp.sub_apply] at n
  have s0 := abs_le.mp (sq_near (abs_coor h i 0) (abs_coor h j 0) i0 j0)
  have s1 := abs_le.mp (sq_near (abs_coor h i 1) (abs_coor h j 1) i1 j1)
  have s2 := abs_le.mp (sq_near (abs_coor h i 2) (abs_coor h j 2) i2 j2)
  have p : 0 ≤ chord (conf a₁ b₁ c₁ d₁) i j := norm_nonneg _
  have q : 2 ^ 68 * chord (conf a₁ b₁ c₁ d₁) i j ^ 2 = 2 ^ 68 * ((conf a₁ b₁ c₁ d₁ i 0 - conf a₁ b₁ c₁ d₁ j 0) ^ 2 + (conf a₁ b₁ c₁ d₁ i 1 - conf a₁ b₁ c₁ d₁ j 1) ^ 2 +
    (conf a₁ b₁ c₁ d₁ i 2 - conf a₁ b₁ c₁ d₁ j 2) ^ 2) := by rw [← n]; rfl
  rw [e] at c1' c2'
  constructor
  · refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow]; norm_num at *; linarith
  · refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow]; norm_num at *; linarith

end T28.Ref.Cert
