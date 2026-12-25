import T28.TwoTri
import T28.TwoCap
import T28.FanCycle

/-! `triCheck` proves `Fan.TriData.Cert`. -/
noncomputable section
namespace T28.Two
open Finset Zonal

theorem tab_length (n : ℕ) (f : ℕ → ℤ) : (tab n f).length = n := by simp [tab]

theorem tab_getD {n l : ℕ} (hl : l < n) (f : ℕ → ℤ) : (tab n f).getD l 0 = f l := by
  simp [tab, List.getD_eq_getElem?_getD, hl]

theorem serD_tab (f : ℕ → ℤ) (t : ℝ) :
    serD 0 (tab 16 f) t = f 0 + ∑ l ∈ Icc 1 15, (f l : ℝ) * P l t := by
  rw [serD, tab_length, sum_range_succ', sum_Icc_shift, add_comm, tab_getD (by norm_num),
    show Zonal.D 0 0 t = 1 from P_zero t, mul_one]
  refine congrArg _ ?_
  exact sum_congr rfl fun l hl => by rw [tab_getD (by have := mem_range.mp hl; omega)]; rfl

theorem sumI_tab (f : ℕ → ℤ) : (sumI (tab 16 f) : ℝ) = f 0 + ∑ l ∈ Icc 1 15, (f l : ℝ) := by
  rw [sumI_eq, tab_length, sum_range_succ', sum_Icc_shift, add_comm, tab_getD (by norm_num)]
  refine congrArg _ ?_
  exact sum_congr rfl fun l hl => by rw [tab_getD (by have := mem_range.mp hl; omega)]

theorem rad_low {r : ℝ} (r0 : 0 < r) (r2 : r < 2) :
    (1024 * r + 128 * r^3 + 24 * r^5 + 5 * r^7) / 2048 ≤ r / √(4 - r^2) := by
  have p : 0 < 4 - r^2 := by nlinarith
  rw [le_div_iff₀ (Real.sqrt_pos.mpr p)]
  have b : (1024 + 128 * r^2 + 24 * r^4 + 5 * r^6) / 2048 * √(4 - r^2) ≤ 1 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [mul_pow, Real.sq_sqrt p.le]
    have e : ((1024 + 128 * r^2 + 24 * r^4 + 5 * r^6) / 2048)^2 * (4 - r^2) =
        1 - (8960 * r^8 + 896 * r^10 + 140 * r^12 + 25 * r^14) / 2048^2 := by ring
    rw [e]
    have : 0 ≤ (8960 * r^8 + 896 * r^10 + 140 * r^12 + 25 * r^14) / 2048^2 := by positivity
    linarith
  calc _ = r * ((1024 + 128 * r^2 + 24 * r^4 + 5 * r^6) / 2048 * √(4 - r^2)) := by ring
    _ ≤ r * 1 := mul_le_mul_of_nonneg_left b r0.le
    _ = r := mul_one r

theorem serD_16 {h : List ℤ} (hh : h.length = 16) (t : ℝ) :
    serD 0 h t = h.getD 0 0 + ∑ l ∈ Icc 1 15, (h.getD l 0 : ℝ) * P l t := by
  rw [serD, hh, sum_range_succ', sum_Icc_shift, add_comm, show Zonal.D 0 0 t = 1 from P_zero t, mul_one]
  exact congrArg _ (sum_congr rfl fun l _ => rfl)

theorem sumI_16 {h : List ℤ} (hh : h.length = 16) : (sumI h : ℝ) = ∑ l ∈ range 16, (h.getD l 0 : ℝ) := by
  rw [sumI_eq, hh]

/-- The cosine of a far point in terms of a line. -/
theorem cos_line {s m u w X : ℝ} (ms : m ≤ s) (m1 : m ^ 2 < 1) (u0 : 0 ≤ u) (u1 : u < 1) (s0 : 0 ≤ s) (w0 : 0 ≤ w) (ws : w ≤ s)
    (h : X ^ 2 * (1 - u ^ 2) ≤ w ^ 2 - u ^ 2) :
    X * (√(1 - m ^ 2) * √(1 - u ^ 2)) ≤ s - m * u := by
  have gap : 0 ≤ s - m * u := by nlinarith [mul_le_mul_of_nonneg_right ms u0, mul_nonneg s0 (sub_nonneg.mpr u1.le)]
  have pm : 0 ≤ 1 - m ^ 2 := by linarith
  have pu : 0 ≤ 1 - u ^ 2 := by nlinarith
  refine abs_le_of_sq_le_sq' ?_ gap |>.2
  rw [mul_pow, mul_pow, Real.sq_sqrt pm, Real.sq_sqrt pu]
  have a : (s ^ 2 - u ^ 2) * (1 - m ^ 2) ≤ (s - m * u) ^ 2 := by nlinarith [sq_nonneg (u - s * m)]
  have ww : w ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ w0 ws 2
  have b := mul_le_mul_of_nonneg_right (h.trans (sub_le_sub_right ww _)) pm
  linarith

variable (D : TriDat)

def triR : Fan.TriData where
  m := coefs D.S D.m
  ρ l := (D.rho.getD l 0 : ℝ) / D.R
  e l := (D.e.getD l 0 : ℝ) / D.S
  f l := (D.f.getD l 0 : ℝ) / D.T
  g l := (D.g.getD l 0 : ℝ) / D.T
  z := (D.z : ℝ) / D.S
  c := (D.c : ℝ) / D.S
  w0 := (D.w0 : ℝ) / D.S
  w1 := (D.w1 : ℝ) / D.S

variable {D}

theorem uR (T0 : (0 : ℝ) < D.T) (l : ℕ) (a : ℤ) : (triR D).u l (a / 1000) = uI D a l / (1000 * D.T) := by
  simp only [Fan.TriData.u, triR, uI]; push_cast; field_simp

theorem wR (S0 : (0 : ℝ) < D.S) (a : ℤ) : (triR D).w (a / 1000) = wI D a / (1000 * D.S) := by
  simp only [Fan.TriData.w, triR, wI]; push_cast; field_simp

theorem one_at (S0 : (0 : ℝ) < D.S) (T0 : (0 : ℝ) < D.T) (R0 : (0 : ℝ) < D.R) (a μ : ℤ) (t : ℝ) :
    serD 0 (oneL D a μ) t = 2 * D.R * D.S * (1000 * D.T)^2 * ((triR D).one (a / 1000) t + (triR D).w (a / 1000) - μ / D.S) := by
  have s1 : ∑ l ∈ Icc 1 15, (triR D).ρ l * ((triR D).u l (a / 1000) * ((triR D).e l * P l t + (triR D).u l (a / 1000) / 2)) =
      (∑ l ∈ Icc 1 15, 2000 * D.T * (D.rho.getD l 0 * (uI D a l * D.e.getD l 0) : ℝ) * P l t +
        D.S * ∑ l ∈ Icc 1 15, (D.rho.getD l 0 * (uI D a l * uI D a l) : ℝ)) / (2 * D.R * D.S * (1000 * D.T)^2) := by
    rw [mul_sum, ← sum_add_distrib, sum_div]
    refine sum_congr rfl fun l _ => ?_
    rw [uR T0]; simp only [triR]; field_simp; ring
  rw [Fan.TriData.one, s1, uR T0, wR S0, oneL, serD_tab, if_pos rfl]
  have s2 : ∑ l ∈ Icc 1 15, ((if l = 0 then (wI D a - 1000 * μ) * (2000 * D.R * (D.T * D.T)) - 54 * uI D a 0 * (D.R * D.S * (1000 * D.T))
        - D.S * sumI (tab 16 fun l => if l = 0 then 0 else D.rho.getD l 0 * (uI D a l * uI D a l))
      else -(2000 * D.T * (D.rho.getD l 0 * (uI D a l * D.e.getD l 0))) : ℤ) : ℝ) * P l t =
      -∑ l ∈ Icc 1 15, 2000 * D.T * (D.rho.getD l 0 * (uI D a l * D.e.getD l 0) : ℝ) * P l t := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun l hl => ?_
    rw [if_neg (by have := (mem_Icc.mp hl).1; omega)]; push_cast; ring
  have s3 : ∑ l ∈ Icc 1 15, ((if l = 0 then 0 else D.rho.getD l 0 * (uI D a l * uI D a l) : ℤ) : ℝ) =
      ∑ l ∈ Icc 1 15, (D.rho.getD l 0 * (uI D a l * uI D a l) : ℝ) := by
    refine sum_congr rfl fun l hl => ?_
    rw [if_neg (by have := (mem_Icc.mp hl).1; omega)]; push_cast; ring
  rw [s2]
  push_cast
  rw [sumI_tab, s3, if_pos rfl]
  generalize ∑ l ∈ Icc 1 15, 2000 * (D.T : ℝ) * (D.rho.getD l 0 * (uI D a l * D.e.getD l 0) : ℝ) * P l t = A
  generalize ∑ l ∈ Icc 1 15, (D.rho.getD l 0 * (uI D a l * uI D a l) : ℝ) = B
  field_simp; push_cast; ring

theorem two_at (S0 : (0 : ℝ) < D.S) (T0 : (0 : ℝ) < D.T) (R0 : (0 : ℝ) < D.R) (a a' : ℤ) (t : ℝ) :
    serD 0 (twoL D a a') t = D.R * D.S * (1000 * D.T)^2 * ((triR D).two (a / 1000) (a' / 1000) t -
      ((triR D).w (a / 1000) + (triR D).w (a' / 1000)) / 2) := by
  have s1 : ∑ l ∈ Icc 1 15, (triR D).ρ l * ((triR D).u l (a / 1000) * (triR D).u l (a' / 1000) * P l t) =
      (∑ l ∈ Icc 1 15, (D.rho.getD l 0 * (uI D a l * uI D a' l) : ℝ) * P l t) / (D.R * (1000 * D.T)^2) := by
    rw [sum_div]
    refine sum_congr rfl fun l _ => ?_
    rw [uR T0, uR T0]; simp only [triR]; field_simp
  rw [Fan.TriData.two, s1, wR S0, wR S0, twoL, serD_tab, if_pos rfl]
  have s2 : ∑ l ∈ Icc 1 15, ((if l = 0 then -((wI D a + wI D a') * (500 * D.R * (D.T * D.T)))
      else -(D.S * (D.rho.getD l 0 * (uI D a l * uI D a' l))) : ℤ) : ℝ) * P l t =
      -(D.S * ∑ l ∈ Icc 1 15, (D.rho.getD l 0 * (uI D a l * uI D a' l) : ℝ) * P l t) := by
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun l hl => ?_
    rw [if_neg (by have := (mem_Icc.mp hl).1; omega)]; push_cast; ring
  rw [s2]
  generalize ∑ l ∈ Icc 1 15, (D.rho.getD l 0 * (uI D a l * uI D a' l) : ℝ) * P l t = A
  push_cast
  field_simp; ring

theorem rest_at (S0 : (0 : ℝ) < D.S) (c : ℤ) (t : ℝ) :
    serD 0 (restL D c) t = -(c + D.S * (triR D).lin t) := by
  rw [restL, serD_tab, if_pos rfl, Fan.TriData.lin, mul_sum]
  have : ∑ l ∈ Icc 1 15, ((if l = 0 then -c else -D.e.getD l 0 : ℤ) : ℝ) * P l t =
      -∑ l ∈ Icc 1 15, D.S * ((triR D).e l * P l t) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun l hl => ?_
    rw [if_neg (by have := (mem_Icc.mp hl).1; omega)]; simp only [triR]; push_cast; field_simp
  rw [this]; push_cast; ring

/-- The contribution of a plane is concave in its height. -/
theorem one_concave (rho0 : ∀ l ∈ Icc 1 15, 0 ≤ (triR D).ρ l) {θ p q s m : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (hs : s = (1 - θ) * p + θ * q) :
    (1 - θ) * ((triR D).one p m + (triR D).w p) + θ * ((triR D).one q m + (triR D).w q) ≤ (triR D).one s m + (triR D).w s := by
  have us (l : ℕ) : (triR D).u l s = (1 - θ) * (triR D).u l p + θ * (triR D).u l q := by
    simp only [Fan.TriData.u, hs]; ring
  have w : (triR D).w s = (1 - θ) * (triR D).w p + θ * (triR D).w q := by simp only [Fan.TriData.w, hs]; ring
  have k : ∑ l ∈ Icc 1 15, (triR D).ρ l * ((triR D).u l s * ((triR D).e l * P l m + (triR D).u l s / 2)) ≤
      (1 - θ) * ∑ l ∈ Icc 1 15, (triR D).ρ l * ((triR D).u l p * ((triR D).e l * P l m + (triR D).u l p / 2)) +
      θ * ∑ l ∈ Icc 1 15, (triR D).ρ l * ((triR D).u l q * ((triR D).e l * P l m + (triR D).u l q / 2)) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun l hl => ?_
    rw [us]
    have := mul_nonneg (rho0 l hl) (mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg ((triR D).u l p - (triR D).u l q)))
    nlinarith only [this]
  rw [Fan.TriData.one, Fan.TriData.one, Fan.TriData.one, us 0, w]
  linarith

theorem oneOk_sound (hX : D.X = 2 * D.H) (S0 : (0 : ℝ) < D.S) (T0 : (0 : ℝ) < D.T) (R0 : (0 : ℝ) < D.R) {a μ v : ℤ} {c : List ℤ}
    (h : oneOk D a μ v c = true) {t : ℝ} (h0 : -0.3 ≤ t) (h1 : t ≤ v / 1000) :
    (μ : ℝ) / D.S < (triR D).one (a / 1000) t + (triR D).w (a / 1000) := by
  simp only [oneOk, Bool.and_eq_true, beq_iff_eq] at h
  have k := (Rel.lin D.X (oneL D a μ) leg).posOn hX (by norm_num) h.1 (x := t)
    (by push_cast; linarith) (by rw [h.2]; push_cast; linarith)
  rw [lin_leg _ (by rw [oneL, tab_length]; norm_num), one_at S0 T0 R0] at k
  have k := pos_of_mul_pos_right k (by norm_num)
  have k := pos_of_mul_pos_right k (by positivity)
  linarith

theorem twoOk_sound (hX : D.X = 2 * D.H) (S0 : (0 : ℝ) < D.S) (T0 : (0 : ℝ) < D.T) (R0 : (0 : ℝ) < D.R) {a a' lo hi : ℤ} {c : List ℤ}
    (h : twoOk D a a' lo hi c = true) {t : ℝ} (h0 : (lo : ℝ) / 1000 ≤ t) (h1 : t ≤ hi / 1000) :
    ((triR D).w (a / 1000) + (triR D).w (a' / 1000)) / 2 < (triR D).two (a / 1000) (a' / 1000) t := by
  simp only [twoOk, Bool.and_eq_true, beq_iff_eq] at h
  have k := (Rel.lin D.X (twoL D a a') leg).posOn hX (by norm_num) h.1 (x := t)
    (by push_cast; linarith) (by rw [h.2]; push_cast; linarith)
  rw [lin_leg _ (by rw [twoL, tab_length]; norm_num), two_at S0 T0 R0] at k
  have k := pos_of_mul_pos_right k (by norm_num)
  have k := pos_of_mul_pos_right k (by positivity)
  linarith

/-- The cross terms are bilinear in the two heights. -/
theorem cross_box {p q s s' t : ℝ} (pq : p < q) (h0 : p ≤ s) (h1 : s ≤ q) (h0' : p ≤ s') (h1' : s' ≤ q)
    (a : ((triR D).w p + (triR D).w p) / 2 ≤ (triR D).two p p t) (b : ((triR D).w p + (triR D).w q) / 2 ≤ (triR D).two p q t)
    (c : ((triR D).w q + (triR D).w q) / 2 ≤ (triR D).two q q t) :
    ((triR D).w s + (triR D).w s') / 2 ≤ (triR D).two s s' t := by
  have bi : (triR D).two s s' t * (q - p)^2 = (q - s) * (q - s') * (triR D).two p p t + (q - s) * (s' - p) * (triR D).two p q t +
      (s - p) * (q - s') * (triR D).two p q t + (s - p) * (s' - p) * (triR D).two q q t := by
    simp only [Fan.TriData.two, neg_mul, mul_neg, ← neg_add, neg_inj, sum_mul, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    simp only [Fan.TriData.u]; ring
  have x0 := mul_le_mul_of_nonneg_left a (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h1'))
  have x1 := mul_le_mul_of_nonneg_left b (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h0'))
  have x2 := mul_le_mul_of_nonneg_left b (mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h1'))
  have x3 := mul_le_mul_of_nonneg_left c (mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h0'))
  have w : ((triR D).w s + (triR D).w s') / 2 * (q - p)^2 = (q - s) * (q - s') * (((triR D).w p + (triR D).w p) / 2) +
      (q - s) * (s' - p) * (((triR D).w p + (triR D).w q) / 2) + (s - p) * (q - s') * (((triR D).w p + (triR D).w q) / 2) +
      (s - p) * (s' - p) * (((triR D).w q + (triR D).w q) / 2) := by simp only [Fan.TriData.w]; ring
  have p0 : 0 < (q - p)^2 := by have := sub_pos.mpr pq; positivity
  refine le_of_mul_le_mul_right ?_ p0
  rw [w, bi]; linarith

theorem resid_pos (hX : D.X = 2 * D.H) {n : ℕ} {F : ℝ → ℝ} {a : PK} (rel : Rel D.X a F) {c hi : ℤ} {l : List ℤ}
    (h : posOn D.X D.H n a 1000 c l = true) (hl : last c l = hi) {r : ℝ} (h0 : (c : ℝ) / 1000 ≤ r) (h1 : r ≤ hi / 1000) : 0 < F r :=
  rel.posOn hX (by norm_num) h (by push_cast; linarith) (by rw [hl]; push_cast; linarith)

theorem nearOk_sound (hX : D.X = 2 * D.H) (S0 : (0 : ℝ) < D.S) {μ t k r0 : ℤ} {l : List ℤ} (h : nearOk D μ t k r0 l = true)
    {r : ℝ} (h0 : 0.562 ≤ r) (h1 : r ≤ r0 / 1000) (r2 : r < 2) :
    0 < (D.b : ℝ) / D.S + r⁻¹ + (triR D).lin (1 - r^2/2) + μ / D.S + D.c / D.S * (2 * (r / √(4 - r^2) * (t / 10000)) - 1) := by
  simp only [nearOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨k0, kt⟩, hp, hl⟩ := h
  have rr : 0 < r := by linarith
  have rel : Rel D.X (nearO (pk D.X) D μ k) fun x => nearO (at' x) D μ k :=
    (resid_rel D.X D.S _).add ((Rel.of D.X _).smul _)
  have a := resid_pos hX rel hp hl (r := r) (by push_cast; linarith) h1
  have e : nearO (at' r) D μ k = residO (at' r) D.S (restL D (D.b + μ - D.c)) +
      ((4398046511104 * k : ℤ) : ℝ) * ev [0, 0, 1024, 0, 128, 0, 24, 0, 5] r := rfl
  rw [e, residO_at r _ _ (by rw [restL, tab_length]; norm_num), rest_at S0] at a
  simp only [ev_cons, ev_nil] at a
  push_cast at a
  have k0' : (0 : ℝ) ≤ k := by exact_mod_cast k0
  have kt' : (10240000 * k : ℝ) ≤ D.c * t := by exact_mod_cast kt
  have rl := rad_low rr r2
  have m1 := mul_le_mul_of_nonneg_left rl (by positivity : (0 : ℝ) ≤ 2048 * k)
  have m2 := mul_le_mul_of_nonneg_right (by linarith : (2048 * k : ℝ) ≤ 2 * D.c * t / 10000) (div_nonneg rr.le (Real.sqrt_nonneg (4 - r^2)))
  have key : 0 < (D.S + r * (D.b + μ - D.c + D.S * (triR D).lin (1 - r^2/2)) + r * (2 * D.c * t / 10000 * (r / √(4 - r^2))) : ℝ) := by
    have := mul_le_mul_of_nonneg_left (m1.trans m2) rr.le
    nlinarith only [a, this]
  have : (D.b : ℝ) / D.S + r⁻¹ + (triR D).lin (1 - r^2/2) + μ / D.S + D.c / D.S * (2 * (r / √(4 - r^2) * (t / 10000)) - 1) =
      (D.S + r * (D.b + μ - D.c + D.S * (triR D).lin (1 - r^2/2)) + r * (2 * D.c * t / 10000 * (r / √(4 - r^2)))) / (r * D.S) := by
    generalize r / √(4 - r^2) = y
    field_simp; ring
  rw [this]; positivity

theorem far_sound (hX : D.X = 2 * D.H) (S0 : (0 : ℝ) < D.S) {μ α β ka kb r1 : ℤ} {l : List ℤ}
    (hp : posOn D.X D.H 33 (farO (pk D.X) D μ ka kb) 1000 r1 l = true) (hl : last r1 l = 1092)
    (h1 : 1000 * ka ≤ 2 * D.c * α) (h2 : 1000 * kb ≤ 2 * D.c * β)
    {r : ℝ} (rr : 0 < r) (a0 : (r1 : ℝ) / 1000 ≤ r) (a1 : r ≤ 1.092) :
    0 < (D.b : ℝ) / D.S + r⁻¹ + (triR D).lin (1 - r^2/2) + μ / D.S + D.c / D.S * (2 * ((β + r * α) / 1000) - 1) := by
  have rel : Rel D.X (farO (pk D.X) D μ ka kb) fun x => farO (at' x) D μ ka kb :=
    (resid_rel D.X D.S _).add ((Rel.of D.X _).smul _)
  have a := resid_pos hX rel hp hl (r := r) a0 (by push_cast; linarith)
  have e : farO (at' r) D μ ka kb = residO (at' r) D.S (restL D (D.b + μ - D.c)) +
      ((4398046511104 : ℤ) : ℝ) * ev [0, kb, ka] r := rfl
  rw [e, residO_at r _ _ (by rw [restL, tab_length]; norm_num), rest_at S0] at a
  simp only [ev_cons, ev_nil] at a
  push_cast at a
  have h1' : (1000 * ka : ℝ) ≤ 2 * D.c * α := by exact_mod_cast h1
  have h2' : (1000 * kb : ℝ) ≤ 2 * D.c * β := by exact_mod_cast h2
  have key : 0 < (D.S + r * (D.b + μ - D.c + D.S * (triR D).lin (1 - r^2/2)) + r * (2 * D.c * (β + r * α) / 1000) : ℝ) := by
    have x1 := mul_le_mul_of_nonneg_left h1' (mul_nonneg rr.le rr.le)
    have x2 := mul_le_mul_of_nonneg_left h2' rr.le
    nlinarith only [a, x1, x2]
  have : (D.b : ℝ) / D.S + r⁻¹ + (triR D).lin (1 - r^2/2) + μ / D.S + D.c / D.S * (2 * ((β + r * α) / 1000) - 1) =
      (D.S + r * (D.b + μ - D.c + D.S * (triR D).lin (1 - r^2/2)) + r * (2 * D.c * (β + r * α) / 1000)) / (r * D.S) := by
    field_simp; ring
  rw [this]; positivity

theorem row_sound (hX : D.X = 2 * D.H) (S0 : (0 : ℝ) < D.S) (T0 : (0 : ℝ) < D.T) (R0 : (0 : ℝ) < D.R) (c0 : (0 : ℝ) ≤ D.c)
    (rho0 : ∀ l ∈ Icc 1 15, 0 ≤ (triR D).ρ l) {o : TriRow} (h : triRowOk D o = true)
    {s m r x : ℝ} (h0 : (o.w : ℝ) / 1000 ≤ s) (h1 : s ≤ o.v / 1000) (m0 : -0.3 ≤ m) (ms : m ≤ s) (r0 : 0.562 ≤ r) (r1 : r ≤ 1.0916)
    (hx : x * (√(1 - m^2) * √(1 - (1 - r^2/2)^2)) = s - m * (1 - r^2/2)) :
    0 < (D.b : ℝ) / D.S + r⁻¹ + (triR D).lin (1 - r^2/2) + ((triR D).one s m + (triR D).w s) + D.c / D.S * (2 * x - 1) := by
  simp only [triRowOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨w8, wv, v9, t0, t1⟩, o0, o1, n0, n1, ⟨rp, rq⟩, ⟨r5, r6⟩, ⟨k1, k2, k3, k4⟩, f1, f2, l1, l2, c1, c2⟩ := h
  have w8' : (838 : ℝ) ≤ o.w := by exact_mod_cast w8
  have wv' : (o.w : ℝ) < o.v := by exact_mod_cast wv
  have v9' : (o.v : ℝ) ≤ 960 := by exact_mod_cast v9
  have O0 := oneOk_sound hX S0 T0 R0 o0 m0 (ms.trans h1)
  have O1 := oneOk_sound hX S0 T0 R0 o1 m0 (ms.trans h1)
  have rr : 0 < r := by linarith
  have cs0 : 0 ≤ (D.c : ℝ) / D.S := by positivity
  have s0 : 0.838 ≤ s := by linarith
  have s1 : s ≤ 0.96 := by linarith
  have m1 : m^2 < 1 := by nlinarith only [m0, ms, s1]
  -- position in the bin
  set θ := (1000 * s - o.w) / (o.v - o.w) with hθ
  have dp : (0 : ℝ) < o.v - o.w := sub_pos.mpr wv'
  have θ0 : 0 ≤ θ := div_nonneg (by linarith) dp.le
  have θ1 : θ ≤ 1 := by rw [hθ, div_le_one dp]; linarith
  have es : s = (1 - θ) * (o.w / 1000) + θ * (o.v / 1000) := by
    have : θ * (o.v - o.w) = 1000 * s - o.w := div_mul_cancel₀ _ dp.ne'
    linarith
  have con := one_concave (D := D) rho0 θ0 θ1 es (m := m)
  have low : (1 - θ) * ((o.m0 : ℝ) / D.S) + θ * (o.m1 / D.S) ≤ (triR D).one s m + (triR D).w s :=
    le_trans (add_le_add (mul_le_mul_of_nonneg_left O0.le (sub_nonneg.mpr θ1)) (mul_le_mul_of_nonneg_left O1.le θ0)) con
  set u := 1 - r^2/2 with hu
  have u0 : 0.4 ≤ u := by rw [hu]; nlinarith only [r1, r0]
  have u1 : u < 1 := by rw [hu]; nlinarith only [r0]
  have uu : u^2 < 1 := by nlinarith only [u0, u1]
  have Q0 : 0 < √(1 - m^2) * √(1 - u^2) := mul_pos (Real.sqrt_pos.mpr (sub_pos.mpr m1)) (Real.sqrt_pos.mpr (sub_pos.mpr uu))
  rcases le_total (s^2) u with near | far
  · have rs : r^2 ≤ 2 - 2 * s^2 := by rw [hu] at near; linarith
    have rq' : (2000000 : ℝ) ≤ o.r0 * o.r0 + 2 * (o.w * o.w) := by exact_mod_cast rq
    have rp' : (0 : ℝ) < o.r0 := by exact_mod_cast rp
    have r7 : r ≤ o.r0 / 1000 := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have : ((o.w : ℝ) / 1000)^2 ≤ s^2 := pow_le_pow_left₀ (by positivity) h0 2
      rw [div_pow] at this ⊢
      rw [le_div_iff₀ (by norm_num)]; rw [div_le_iff₀ (by norm_num)] at this; nlinarith only [this, rs, rq']
    have N0 := nearOk_sound hX S0 n0 r0 r7 (by linarith)
    have N1 := nearOk_sound hX S0 n1 r0 r7 (by linarith)
    have p4 : 0 < 4 - r^2 := by nlinarith only [r1, r0]
    set y := r / √(4 - r^2) with hy
    have y0 : 0 ≤ y := by positivity
    have y2 : y^2 * (1 + u) = 1 - u := by
      rw [hy, div_pow, Real.sq_sqrt p4.le, hu]; field_simp; ring
    -- the line below the slope
    have tan := posCuts_sound _ (by norm_num) 0 o.cT c1 (x := θ) (by push_cast; linarith) (by rw [c2]; push_cast; linarith)
    simp only [ev_sub, ev_mul, ev_smul, ev_cons, ev_nil] at tan
    push_cast at tan
    set L := ((1 - θ) * o.t0 + θ * o.t1) / 10000 with hL
    have L2 : L^2 * (1 - s^2) ≤ s^2 := by
      have e1 : (o.w : ℝ) + θ * (o.v - o.w) = 1000 * s := by rw [es]; ring
      have e2 : (o.t0 : ℝ) + θ * (o.t1 - o.t0) = 10000 * L := by rw [hL]; ring
      simp only [mul_zero, add_zero] at tan
      rw [e1, e2] at tan
      nlinarith only [tan]
    have t0' : (0 : ℝ) ≤ o.t0 := by exact_mod_cast t0
    have t1' : (0 : ℝ) ≤ o.t1 := by exact_mod_cast t1
    have cn := Fan.cos_near (t := y * L) (by linarith : 0 < s) le_rfl (by linarith) ms m1 u1 near (by
      have : (y * L)^2 * (1 - s^2) * (1 + u) = (L^2 * (1 - s^2)) * (y^2 * (1 + u)) := by ring
      rw [this, y2]; exact mul_le_mul_of_nonneg_right L2 (by linarith))
    rw [← hx] at cn
    have xl := le_of_mul_le_mul_right cn Q0
    have P0 := mul_nonneg (sub_nonneg.mpr θ1) N0.le
    have P1 := mul_nonneg θ0 N1.le
    have pp : 0 < (1 - θ) * ((D.b : ℝ) / D.S + r⁻¹ + (triR D).lin u + o.m0 / D.S + D.c / D.S * (2 * (y * (o.t0 / 10000)) - 1)) +
        θ * ((D.b : ℝ) / D.S + r⁻¹ + (triR D).lin u + o.m1 / D.S + D.c / D.S * (2 * (y * (o.t1 / 10000)) - 1)) := by
      rcases θ0.eq_or_lt with z | z
      · rw [← z]; simpa using N0
      · exact add_pos_of_nonneg_of_pos P0 (mul_pos z N1)
    have ce := mul_le_mul_of_nonneg_left xl cs0
    rw [hL] at ce
    linarith
  · have r8 : (o.r1 : ℝ) / 1000 ≤ r := by
      rcases r6 with e | e
      · rw [e]; push_cast; linarith
      · refine le_of_sq_le_sq ?_ rr.le
        have e' : (o.r1 * o.r1 + 2 * (o.v * o.v) : ℝ) ≤ 2000000 := by exact_mod_cast e
        have : s^2 ≤ ((o.v : ℝ) / 1000)^2 := pow_le_pow_left₀ (by linarith) h1 2
        rw [div_pow, le_div_iff₀ (by norm_num)] at this
        rw [div_pow, div_le_iff₀ (by norm_num)]
        rw [hu] at far
        nlinarith only [this, far, e']
    have F := far_sound hX S0 f1 f2 k1 k2 rr r8 (by linarith)
    have line := posCuts_sound _ (by norm_num) o.r1 o.cL l1 (x := r) (by push_cast; linarith) (by rw [l2]; push_cast; linarith)
    simp only [ev_sub, ev_add, ev_mul, ev_smul, ev_cons, ev_nil] at line
    push_cast at line
    have cl := cos_line (X := (o.β + r * o.α) / 1000) (w := o.w / 1000) ms m1 (by linarith) u1 (by linarith) (by positivity) h0 (by
      have : 1 - u^2 = (4 * r^2 - r^4) / 4 := by rw [hu]; ring
      have e2 : ((o.w : ℝ) / 1000)^2 - u^2 = ((o.w : ℝ) / 1000)^2 - 1 + (1 - u^2) := by ring
      rw [e2, this]
      nlinarith only [line])
    rw [← hx] at cl
    have xl := le_of_mul_le_mul_right cl Q0
    have k3' : (o.mm : ℝ) / D.S ≤ o.m0 / D.S := div_le_div_of_nonneg_right (by exact_mod_cast k3) S0.le
    have k4' : (o.mm : ℝ) / D.S ≤ o.m1 / D.S := div_le_div_of_nonneg_right (by exact_mod_cast k4) S0.le
    have mix : (o.mm : ℝ) / D.S ≤ (1 - θ) * ((o.m0 : ℝ) / D.S) + θ * (o.m1 / D.S) := by
      nlinarith only [mul_le_mul_of_nonneg_left k3' (sub_nonneg.mpr θ1), mul_le_mul_of_nonneg_left k4' θ0]
    have ce := mul_le_mul_of_nonneg_left xl cs0
    linarith

theorem rowChain_sound : ∀ (l : List TriRow) (a : ℤ), rowChain a l = true → ∀ s : ℝ, (a : ℝ) / 1000 ≤ s → s ≤ 0.96 →
    ((a : ℝ) / 1000 < s ∨ l ≠ []) → ∃ o ∈ l, (o.w : ℝ) / 1000 ≤ s ∧ s ≤ o.v / 1000
  | [], a, h, s, h0, h1, h2 => by
    simp only [rowChain, beq_iff_eq] at h
    rcases h2 with h2 | h2
    · rw [h] at h2; push_cast at h2; linarith
    · exact absurd rfl h2
  | o :: l, a, h, s, h0, h1, h2 => by
    simp only [rowChain, Bool.and_eq_true, beq_iff_eq] at h
    rcases le_or_gt s (o.v / 1000) with c | c
    · exact ⟨o, List.mem_cons_self, by rw [← h.1]; exact h0, c⟩
    · obtain ⟨p, hp, q⟩ := rowChain_sound l o.v h.2 s c.le h1 (.inl c)
      exact ⟨p, List.mem_cons_of_mem _ hp, q⟩

theorem cert_of (h : triCheck D = true) : (triR D).Cert := by
  simp only [triCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨hX, ⟨S0, T0, R0, c0⟩, ⟨lm, le, lf, lg, lr⟩, pay, ⟨hr, hr'⟩, ⟨hz, hz'⟩, ⟨hq, hq'⟩, hi, ⟨x0, x1, x2, x3, x4, x5⟩, hb, hc, ha⟩ := h
  have S0' : (0 : ℝ) < D.S := by exact_mod_cast S0
  have T0' : (0 : ℝ) < D.T := by exact_mod_cast T0
  have R0' : (0 : ℝ) < D.R := by exact_mod_cast R0
  have c0' : (0 : ℝ) ≤ D.c := by exact_mod_cast c0
  rw [List.all_eq_true] at pay ha
  have rho0 : ∀ l ∈ Icc 1 15, 0 ≤ (triR D).ρ l := fun l hl => by
    have p := pay l (List.mem_range.mpr (by have := (mem_Icc.mp hl).2; omega))
    simp only [Bool.and_eq_true, decide_eq_true_eq] at p
    exact div_nonneg (by exact_mod_cast p.1) R0'.le
  have base : (D.b : ℝ) / D.S ≤ (triR D).base / 3 := by
    have hb' : (6 * D.b * (D.R * D.S * 1000000) + 2 * 310491543 * (D.R * (D.S * D.S)) : ℝ) ≤
      1000000 * ((729 * D.m.getD 0 0 - 27 * sumI D.m + 48 * D.z) * (D.R * D.S) -
        sumI (tab 16 fun l => if l = 0 then 0 else D.rho.getD l 0 * (D.e.getD l 0 * D.e.getD l 0))) := by exact_mod_cast hb
    have s3 : ∑ l ∈ Icc 1 15, ((if l = 0 then 0 else D.rho.getD l 0 * (D.e.getD l 0 * D.e.getD l 0) : ℤ) : ℝ) =
        ∑ l ∈ Icc 1 15, (D.rho.getD l 0 * (D.e.getD l 0 * D.e.getD l 0) : ℝ) := by
      refine sum_congr rfl fun l hl => ?_
      rw [if_neg (by have := (mem_Icc.mp hl).1; omega)]; push_cast; ring
    rw [sumI_tab, s3, if_pos rfl, sumI_16 lm] at hb'
    have e1 : ∑ l ∈ range 16, coefs D.S D.m l = (∑ l ∈ range 16, (D.m.getD l 0 : ℝ)) / D.S := by
      rw [sum_div]; rfl
    have e2 : ∑ l ∈ Icc 1 15, (triR D).ρ l * (triR D).e l ^ 2 =
        (∑ l ∈ Icc 1 15, (D.rho.getD l 0 * (D.e.getD l 0 * D.e.getD l 0) : ℝ)) / (D.R * D.S^2) := by
      rw [sum_div]; refine sum_congr rfl fun l _ => ?_
      simp only [triR]; field_simp
    rw [Fan.TriData.base, e2, show (triR D).m = coefs D.S D.m from rfl, e1, show (triR D).z = D.z / D.S from rfl, coefs, U]
    generalize ∑ l ∈ range 16, (D.m.getD l 0 : ℝ) = A at hb' ⊢
    generalize ∑ l ∈ Icc 1 15, (D.rho.getD l 0 * (D.e.getD l 0 * D.e.getD l 0) : ℝ) = B at hb' ⊢
    push_cast at hb'
    have e3 : ((729 * ((D.m.getD 0 0 : ℝ) / D.S) - 27 * (A / D.S)) / 2 - B / (D.R * D.S^2) / 2 + 24 * (D.z / D.S) - 310.491543) / 3 =
        (1000000 * ((729 * D.m.getD 0 0 - 27 * A + 48 * D.z) * (D.R * D.S) - B) - 2 * 310491543 * (D.R * (D.S * D.S))) /
          (6 * (D.R * D.S * 1000000) * D.S) := by field_simp; ring
    rw [e3, div_le_div_iff₀ S0' (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hb' S0'.le]
  refine ⟨fun l hl => ?_, div_nonneg c0' S0'.le, fun r r0 r2 => ?_, fun r r0 r2 => ?_, fun s t s0 s1 t0 ts => ?_,
    fun s s' t s0 s1 s0' s1' t0 t1 => ?_, fun s m r x s0 s1 m0 ms r0 r1 hx => ?_⟩
  · have hl' := mem_Icc.mp hl
    have p := pay l (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at p
    obtain ⟨-, p | ⟨p, q⟩⟩ := p
    · omega
    · refine ⟨div_nonneg (by exact_mod_cast p) S0'.le, q.imp (fun q => ?_) fun ⟨a, b, c⟩ => ?_⟩
      · change 1 ≤ (D.m.getD l 0 : ℝ) / D.S * ((D.rho.getD l 0 : ℝ) / D.R)
        rw [div_mul_div_comm, le_div_iff₀ (by positivity), one_mul]; exact_mod_cast q
      · simp only [triR, a, b, c]; simp
  · have := resid_sound hX S0 (h := D.m) (by omega) (by norm_num) hr (by linarith : 0 < r) (by push_cast; linarith)
      (by rw [hr']; push_cast; linarith)
    rw [show (triR D).m = coefs D.S D.m from rfl, hs_serD _ _ 15 lm]; exact this.le
  · have := resid_sound hX S0 (h := restL D (-D.z)) (by rw [restL, tab_length]; norm_num) (by norm_num) hz (by linarith : 0 < r)
      (by push_cast; linarith) (by rw [hz']; push_cast; linarith)
    rw [rest_at S0', div_lt_iff₀ S0'] at this
    change (D.z : ℝ) / D.S ≤ _
    rw [div_le_iff₀ S0']; push_cast at this; linarith
  · have q := (Rel.lin D.X D.f leg).posOn hX (by norm_num) hq (x := t) (by push_cast; linarith) (by rw [hq']; push_cast; linarith)
    rw [lin_leg _ (by omega)] at q
    have q := pos_of_mul_pos_right q (by norm_num)
    have z := ev_zero hi t
    rw [ev_sub, ev_mul, ev_lin _ (by omega), ev_lin _ (by omega), ser_eq, ser_eq] at z
    simp only [ev_cons, ev_nil] at z
    push_cast at z
    have z' : serD 0 D.g t = t * serD 0 D.f t := by linarith
    have e : (triR D).u 0 s + ∑ l ∈ Icc 1 15, (triR D).u l s * P l t = (s * serD 0 D.f t - serD 0 D.g t) / D.T := by
      rw [serD_16 lf, serD_16 lg, mul_add, mul_sum, add_sub_add_comm, ← sum_sub_distrib, add_div, sum_div]
      refine congrArg₂ _ ?_ (sum_congr rfl fun l _ => ?_)
      · simp only [Fan.TriData.u, triR]; field_simp
      · simp only [Fan.TriData.u, triR]; field_simp
    rw [z', ← sub_mul] at e
    have : 0 ≤ (s - t) * serD 0 D.f t / D.T := div_nonneg (mul_nonneg (sub_nonneg.mpr ts) q.le) T0'.le
    linarith
  · rcases le_total t 0.93 with c | c
    · have a := twoOk_sound hX S0' T0' R0' x0 (t := t) (by push_cast; linarith) (by push_cast; linarith)
      have b := twoOk_sound hX S0' T0' R0' x1 (t := t) (by push_cast; linarith) (by push_cast; linarith)
      have d := twoOk_sound hX S0' T0' R0' x2 (t := t) (by push_cast; linarith) (by push_cast; linarith)
      push_cast at a b d
      exact cross_box (p := 838 / 1000) (q := 960 / 1000) (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) a.le b.le d.le
    · have ss : 0.9054 ≤ s * s' := by linarith
      have g : 0.943 ≤ s := by nlinarith only [ss, s1', s0]
      have g' : 0.943 ≤ s' := by nlinarith only [ss, s1, s0']
      have t2 : t ≤ 0.943 := by nlinarith only [t1, mul_le_mul s1 s1' (by linarith) (by norm_num)]
      have a := twoOk_sound hX S0' T0' R0' x3 (t := t) (by push_cast; linarith) (by push_cast; linarith)
      have b := twoOk_sound hX S0' T0' R0' x4 (t := t) (by push_cast; linarith) (by push_cast; linarith)
      have d := twoOk_sound hX S0' T0' R0' x5 (t := t) (by push_cast; linarith) (by push_cast; linarith)
      push_cast at a b d
      exact cross_box (p := 943 / 1000) (q := 960 / 1000) (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) a.le b.le d.le
  · obtain ⟨o, ho, h0, h1⟩ := rowChain_sound _ _ hc s (by push_cast; linarith) s1 (.inr fun e => by
      rw [e] at hc; exact absurd hc (by decide))
    have k := row_sound hX S0' T0' R0' c0' rho0 (ha o ho) h0 h1 m0 ms r0 r1 hx
    change 0 < (triR D).base / 3 + r⁻¹ + (triR D).lin (1 - r^2/2) + (triR D).one s m + (triR D).w s + D.c / D.S * (2 * x - 1)
    linarith

end T28.Two
