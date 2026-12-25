import T28.FanPlane
import T28.HullCliqueTile
import T28.TwoBound

/-! No point lies inside a 3-cycle of the hull, so every 3-cycle is a face (A15). The bound has one marked point,
the inner point `l`, and the three planes of the 3-cycle. Every plane contributes the shift
`(s - t) Q(t) = ∑ u_d(s) P_d(t)`, which is nonnegative on all points below the plane of height `s`. -/

namespace T28.Fan
open Finset CaseGeometry
open scoped RealInnerProductSpace
noncomputable section

/-- Coefficients of the bound: the minorant `m`, bounds `ρ` of its inverses, the shift `e` of the marked point, the
shift `s * f - g` of a plane of height `s`, the bound `z` for the remaining points, the weight `c` of the angles and
the share `w0 + s * w1` of the cross terms. -/
structure TriData where
  m : ℕ → ℝ
  ρ : ℕ → ℝ
  e : ℕ → ℝ
  f : ℕ → ℝ
  g : ℕ → ℝ
  z : ℝ
  c : ℝ
  w0 : ℝ
  w1 : ℝ

namespace TriData
variable (D : TriData)
def u (d : ℕ) (s : ℝ) : ℝ := s * D.f d - D.g d
def lin (t : ℝ) : ℝ := ∑ d ∈ Icc 1 15, D.e d * Zonal.P d t
/-- Contribution of one plane of height `s` with `m = ⟪l, n⟫`. -/
def one (s m : ℝ) : ℝ :=
  -27 * D.u 0 s - ∑ d ∈ Icc 1 15, D.ρ d * (D.u d s * (D.e d * Zonal.P d m + D.u d s / 2))
/-- Contribution of two planes with `t = ⟪n, n'⟫`. -/
def two (s s' t : ℝ) : ℝ := -∑ d ∈ Icc 1 15, D.ρ d * (D.u d s * D.u d s' * Zonal.P d t)
def w (s : ℝ) : ℝ := D.w0 + s * D.w1
def base : ℝ := (729 * D.m 0 - 27 * ∑ d ∈ range 16, D.m d) / 2 - (∑ d ∈ Icc 1 15, D.ρ d * D.e d ^ 2) / 2 + 24 * D.z - U

structure Cert : Prop where
  pay : ∀ d ∈ Icc 1 15, 0 ≤ D.m d ∧ (1 ≤ D.m d * D.ρ d ∨ (D.e d = 0 ∧ D.f d = 0 ∧ D.g d = 0))
  c0 : 0 ≤ D.c
  res : ∀ r : ℝ, 0.562 ≤ r → r ≤ 2 → Two.hs 15 D.m (1 - r ^ 2 / 2) ≤ r⁻¹
  rest : ∀ r : ℝ, 0.562 ≤ r → r ≤ 2 → D.z ≤ r⁻¹ + D.lin (1 - r ^ 2 / 2)
  cap : ∀ s t : ℝ, 0.838 ≤ s → s ≤ 0.96 → -1 ≤ t → t ≤ s → -D.u 0 s ≤ ∑ d ∈ Icc 1 15, D.u d s * Zonal.P d t
  cross : ∀ s s' t : ℝ, 0.838 ≤ s → s ≤ 0.96 → 0.838 ≤ s' → s' ≤ 0.96 → 0.4 ≤ t → t ≤ 0.26 + 0.74 * (s * s') →
    (D.w s + D.w s') / 2 ≤ D.two s s' t
  inc : ∀ s m r x : ℝ, 0.838 ≤ s → s ≤ 0.96 → -0.3 ≤ m → m ≤ s → 0.562 ≤ r → r ≤ 1.0916 →
    x * (Real.sqrt (1 - m ^ 2) * Real.sqrt (1 - (1 - r ^ 2 / 2) ^ 2)) = s - m * (1 - r ^ 2 / 2) →
    0 < D.base / 3 + r⁻¹ + D.lin (1 - r ^ 2 / 2) + D.one s m + D.w s + D.c * (2 * x - 1)
end TriData

theorem num_m {s m u : ℝ} (s8 : 0.829 ≤ s) (u0 : 0.374 ≤ u)
    (cs : (s - m * u) ^ 2 ≤ (1 - m ^ 2) * (1 - u ^ 2)) (u1 : u ^ 2 < 1) : -0.3 ≤ m := by
  by_contra! bad
  have a1 : 0.94 ≤ s - m * u := by nlinarith
  have b1 : 1 - u ^ 2 ≤ 0.8602 := by nlinarith
  have a2 : (1 - m ^ 2) * (1 - u ^ 2) ≤ 0.8602 := by
    nlinarith [mul_nonneg (sq_nonneg m) (sub_nonneg.mpr u1.le)]
  nlinarith

/-- What is used about one normal `n` and one corner `a`, both seen from `l`. -/
theorem incidence {D : TriData} (C : D.Cert) {l a n : V} (hl : ‖l‖ = 1) (ha : ‖a‖ = 1) (hn : ‖n‖ = 1) {s : ℝ}
    (s0 : 0.838 ≤ s) (s1 : s ≤ 0.96) (na : ⟪n, a⟫ = s) (nl : ⟪n, l⟫ ≤ s) (sep : 0.562 < ‖l - a‖)
    (near : 0.404488 ≤ ⟪l, a⟫) :
    ⟪l, a⟫ ^ 2 < 1 ∧ ⟪l, n⟫ ^ 2 < 1 ∧ -0.3 ≤ ⟪l, n⟫ ∧ 0.449 ≤ ⟪hat l n, hat l a⟫ ∧
      0 < D.base / 3 + (‖l - a‖⁻¹ + D.lin ⟪l, a⟫) + D.one s ⟪l, n⟫ + D.w s + D.c * (2 * ⟪hat l n, hat l a⟫ - 1) := by
  have nl' : ⟪l, n⟫ ≤ s := by rw [real_inner_comm]; exact nl
  have ru : ‖l - a‖ ^ 2 = 2 - 2 * ⟪l, a⟫ := by rw [norm_sub_sq_real, hl, ha]; ring
  have cs : (s - ⟪l, n⟫ * ⟪l, a⟫) ^ 2 ≤ (1 - ⟪l, n⟫ ^ 2) * (1 - ⟪l, a⟫ ^ 2) := by
    have h1 := real_inner_mul_inner_self_le (perp l n) (perp l a)
    rw [perp_inner hl, perp_inner hl, perp_inner hl, na, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn, ha] at h1
    calc _ = (s - ⟪l, n⟫ * ⟪l, a⟫) * (s - ⟪l, n⟫ * ⟪l, a⟫) := sq _
      _ ≤ _ := h1
      _ = _ := by ring
  have key := hat_inner hl hn ha (l := l)
  rw [na] at key
  generalize ⟪hat l n, hat l a⟫ = k at key ⊢
  generalize ⟪l, n⟫ = m at *
  generalize ⟪l, a⟫ = u at *
  generalize ‖l - a‖ = r at *
  clear hl ha hn na nl
  have u1 : u ≤ 0.842078 := by nlinarith only [ru, sep]
  have uu : u ^ 2 < 1 := by nlinarith only [u1, near]
  have m3 := num_m (by linarith only [s0]) (by linarith only [near]) cs uu
  have mm : m ^ 2 < 1 := by nlinarith only [m3, nl', s1]
  replace key := key mm uu
  have S0 : 0 < Real.sqrt (1 - m ^ 2) * Real.sqrt (1 - u ^ 2) :=
    mul_pos (Real.sqrt_pos.mpr (sub_pos.mpr mm)) (Real.sqrt_pos.mpr (sub_pos.mpr uu))
  have ur : 1 - r ^ 2 / 2 = u := by linarith only [ru]
  have r2 : r ≤ 1.0916 := by nlinarith only [ru, near, sep]
  refine ⟨uu, mm, m3, ?_, ?_⟩
  · have low : 0.449 * (Real.sqrt (1 - m ^ 2) * Real.sqrt (1 - u ^ 2)) ≤ s - m * u := by
      rcases le_total (0.838 ^ 2) u with wu | wu
      · exact cos_near (by norm_num) s0 (by linarith only [s1]) nl' mm (by linarith only [u1]) wu
          (by norm_num; linarith only [u1])
      · exact cos_far (by norm_num) s0 nl' mm (by linarith only [near]) wu (by norm_num) (by norm_num)
    rw [← key] at low
    exact le_of_mul_le_mul_right low S0
  · have i := C.inc s m r k s0 s1 m3 nl' sep.le r2 (by rw [ur]; exact key)
    rw [ur] at i
    linarith only [i]

/-- Two of the normals point in different directions. -/
theorem apart3 {a b c p q r : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hr : ‖r‖ = 1) {x y z : ℝ} (x0 : 0 < x) (y0 : 0 < y) (z0 : 0 < z) (e : x • a + y • b + z • c = 0)
    (pa : 0.449 ≤ ⟪p, a⟫) (pb : 0.449 ≤ ⟪p, b⟫) (qb : 0.449 ≤ ⟪q, b⟫) (qc : 0.449 ≤ ⟪q, c⟫) (rc : 0.449 ≤ ⟪r, c⟫)
    (ra : 0.449 ≤ ⟪r, a⟫) : ⟪p, q⟫ ≤ 0.26 := by
  have low {v v' n : V} (hv : ‖v‖ = 1) (hv' : ‖v'‖ = 1) (hn : ‖n‖ = 1) (h1 : 0.449 ≤ ⟪n, v⟫) (h2 : 0.449 ≤ ⟪n, v'⟫) :
      -0.596798 ≤ ⟪v, v'⟫ := by
    have h := real_inner_le_norm n (v + v')
    rw [hn, one_mul, inner_add_right] at h
    have g := norm_add_sq_real v v'
    rw [hv, hv'] at g
    nlinarith only [h, g, h1, h2, norm_nonneg (v + v')]
  have ac := low ha hc hr ra rc
  have bc := low hb hc hq qb qc
  have cc : ⟪c, c⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hc]; norm_num
  have zl : z ≤ 0.596798 * (x + y) := by
    have h := congrArg (fun v => ⟪v, c⟫) e
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left, cc] at h
    nlinarith only [h, mul_le_mul_of_nonneg_left ac x0.le, mul_le_mul_of_nonneg_left bc y0.le]
  have pc : ⟪p, c⟫ ≤ -0.7523 := by
    have h := congrArg (fun v => ⟪p, v⟫) e
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at h
    have : z * ⟪p, c⟫ ≤ z * -0.7523 := by
      nlinarith only [h, mul_le_mul_of_nonneg_left pa x0.le, mul_le_mul_of_nonneg_left pb y0.le, zl, x0, y0]
    exact le_of_mul_le_mul_left this z0
  have pp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp]; norm_num
  have qq : ⟪q, q⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hq]; norm_num
  have h := sq_nonneg ‖(4 : ℝ) • p - (3 : ℝ) • q + (4.356 : ℝ) • c‖
  have g : ‖(4 : ℝ) • p - (3 : ℝ) • q + (4.356 : ℝ) • c‖ ^ 2 =
      16 + 9 + 4.356 ^ 2 - 24 * ⟪p, q⟫ + 8 * 4.356 * ⟪p, c⟫ - 6 * 4.356 * ⟪q, c⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      pp, qq, cc, real_inner_comm p q, real_inner_comm p c, real_inner_comm q c]
    ring
  rw [g] at h
  linarith only [h, pc, qc]

theorem normals_close {l p q : V} (hl : ‖l‖ = 1) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (mp : ⟪l, p⟫ ^ 2 < 1) (mq : ⟪l, q⟫ ^ 2 < 1) (p1 : -0.3 ≤ ⟪l, p⟫) (q1 : -0.3 ≤ ⟪l, q⟫) {s s' : ℝ}
    (p2 : ⟪l, p⟫ ≤ s) (q2 : ⟪l, q⟫ ≤ s') (s0 : 0.838 ≤ s) (s0' : 0.838 ≤ s')
    (k : ⟪hat l p, hat l q⟫ ≤ 0.26) : ⟪p, q⟫ ≤ 0.26 + 0.74 * (s * s') := by
  have key := hat_inner hl hp hq mp mq
  set x := ⟪l, p⟫; set y := ⟪l, q⟫
  have a : Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) ≤ 1 - x * y := by
    rw [← Real.sqrt_mul (by linarith)]
    have xy : 0 ≤ 1 - x * y := by nlinarith
    exact Real.sqrt_le_iff.mpr ⟨xy, by nlinarith only [sq_nonneg (x - y)]⟩
  have b : 0 ≤ Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) := by positivity
  have xy : x * y ≤ s * s' := by
    rcases le_total 0 x with hx | hx
    · rcases le_total 0 y with hy | hy
      · exact mul_le_mul p2 q2 hy (by linarith)
      · nlinarith [mul_nonneg hx (neg_nonneg.mpr hy)]
    · rcases le_total 0 y with hy | hy
      · nlinarith [mul_nonneg (neg_nonneg.mpr hx) hy]
      · nlinarith [mul_nonneg (by linarith : 0 ≤ x + 0.3) (neg_nonneg.mpr hy)]
  nlinarith [mul_le_mul_of_nonneg_right k b]

theorem num_dot {x y z a b : ℝ} (x0 : 0 < x) (y0 : 0 < y) (z0 : 0 < z) (s : 1 ≤ x + y + z)
    (ha : 0.404488 ≤ a) (hb : 0.404488 ≤ b) : 0.404488 ≤ x * 1 + y * a + z * b := by
  nlinarith only [mul_le_mul_of_nonneg_left ha y0.le, mul_le_mul_of_nonneg_left hb z0.le, s, x0]

/-- The energy with one marked point and three planes above all points. -/
theorem energy_bound {D : TriData} (C : D.Cert) {Y : Config} (hy : admissible Y)
    (sep : ∀ i j, i ≠ j → 0.562 < chord Y i j) {l i j k : Label}
    (li : l ≠ i) (lj : l ≠ j) (lk : l ≠ k) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) {n1 n2 n3 : V} {s1 s2 s3 : ℝ}
    (u1 : ‖n1‖ = 1) (u2 : ‖n2‖ = 1) (u3 : ‖n3‖ = 1) (a1 : 0.838 ≤ s1) (b1 : s1 ≤ 0.96) (a2 : 0.838 ≤ s2) (b2 : s2 ≤ 0.96)
    (a3 : 0.838 ≤ s3) (b3 : s3 ≤ 0.96) (m1 : ∀ m, ⟪n1, Y m⟫ ≤ s1) (m2 : ∀ m, ⟪n2, Y m⟫ ≤ s2) (m3 : ∀ m, ⟪n3, Y m⟫ ≤ s3) :
    U + D.base + (‖Y l - Y i‖⁻¹ + D.lin ⟪Y l, Y i⟫) + (‖Y l - Y j‖⁻¹ + D.lin ⟪Y l, Y j⟫) +
      (‖Y l - Y k‖⁻¹ + D.lin ⟪Y l, Y k⟫) + D.one s1 ⟪Y l, n1⟫ + D.one s2 ⟪Y l, n2⟫ + D.one s3 ⟪Y l, n3⟫ +
      D.two s1 s2 ⟪n1, n2⟫ + D.two s2 s3 ⟪n2, n3⟫ + D.two s3 s1 ⟪n3, n1⟫ ≤ energy Y := by
  classical
  have un := hy.2
  have two (i j : Label) : ‖Y i - Y j‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [un, un]; norm_num)
  let W : ∀ d, Two.Feat d := fun d => D.e d • Two.feat d (Y l) + D.u d s1 • Two.feat d n1 + D.u d s2 • Two.feat d n2 +
    D.u d s3 • Two.feat d n3
  have E := Two.free_energy un ({l}ᶜ : Finset Label) 15 D.m W (fun d => D.ρ d * ‖W d‖ ^ 2) (fun d hd => by
      obtain ⟨p0, p1 | ⟨z1, z2, z3⟩⟩ := C.pay d hd
      · exact Two.pays_of p0 p1 _
      · have : W d = 0 := by simp [W, TriData.u, z1, z2, z3]
        simp only [this, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
        exact Two.pays_zero p0) (fun _ _ => 0) (fun a b ab => by
      have := C.res ‖Y a - Y b‖ (sep a b ab).le (two a b)
      rw [← inner_eq_chord un] at this
      rw [add_zero]; exact this)
  have card : (({l}ᶜ : Finset Label).card : ℝ) = 27 := by
    rw [card_compl, card_singleton, Fintype.card_fin]; norm_num
  rw [card] at E
  have split := Two.energy_split Y {l}
  simp only [sum_singleton, sub_self, norm_zero, inv_zero, add_zero] at split
  have norm (d : ℕ) : D.ρ d * ‖W d‖ ^ 2 = D.ρ d * D.e d ^ 2 +
      2 * (D.ρ d * (D.u d s1 * (D.e d * Zonal.P d ⟪Y l, n1⟫ + D.u d s1 / 2))) +
      2 * (D.ρ d * (D.u d s2 * (D.e d * Zonal.P d ⟪Y l, n2⟫ + D.u d s2 / 2))) +
      2 * (D.ρ d * (D.u d s3 * (D.e d * Zonal.P d ⟪Y l, n3⟫ + D.u d s3 / 2))) +
      2 * (D.ρ d * (D.u d s1 * D.u d s2 * Zonal.P d ⟪n1, n2⟫)) +
      2 * (D.ρ d * (D.u d s2 * D.u d s3 * Zonal.P d ⟪n2, n3⟫)) +
      2 * (D.ρ d * (D.u d s3 * D.u d s1 * Zonal.P d ⟪n3, n1⟫)) := by
    have e1 : ⟪n3, n1⟫ = ⟪n1, n3⟫ := real_inner_comm _ _
    have o {v : V} (hv : ‖v‖ = 1) : ⟪Two.feat d v, Two.feat d v⟫ = 1 := by
      rw [Two.inner_feat d hv hv, real_inner_self_eq_norm_sq, hv, one_pow, Zonal.P_one]
    have q {v w : V} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) : ⟪Two.feat d v, Two.feat d w⟫ = Zonal.P d ⟪v, w⟫ := Two.inner_feat d hv hw
    rw [← real_inner_self_eq_norm_sq, e1]
    simp only [W, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, o (un l), o u1, o u2, o u3,
      real_inner_comm (Two.feat d (Y l)) (Two.feat d n1), real_inner_comm (Two.feat d (Y l)) (Two.feat d n2),
      real_inner_comm (Two.feat d (Y l)) (Two.feat d n3), real_inner_comm (Two.feat d n1) (Two.feat d n2),
      real_inner_comm (Two.feat d n2) (Two.feat d n3), real_inner_comm (Two.feat d n1) (Two.feat d n3)]
    rw [q (un l) u1, q (un l) u2, q (un l) u3, q u1 u2, q u2 u3, q u1 u3]
    ring
  have norms : ∑ d ∈ Icc 1 15, D.ρ d * ‖W d‖ ^ 2 = ∑ d ∈ Icc 1 15, D.ρ d * D.e d ^ 2 -
      2 * (D.one s1 ⟪Y l, n1⟫ + 27 * D.u 0 s1) - 2 * (D.one s2 ⟪Y l, n2⟫ + 27 * D.u 0 s2) -
      2 * (D.one s3 ⟪Y l, n3⟫ + 27 * D.u 0 s3) - 2 * D.two s1 s2 ⟪n1, n2⟫ - 2 * D.two s2 s3 ⟪n2, n3⟫ -
      2 * D.two s3 s1 ⟪n3, n1⟫ := by
    rw [sum_congr rfl fun d _ => norm d]
    simp only [sum_add_distrib, ← mul_sum, TriData.one, TriData.two]
    ring
  have inner (m : Label) : D.lin ⟪Y l, Y m⟫ - D.u 0 s1 - D.u 0 s2 - D.u 0 s3 ≤ ∑ d ∈ Icc 1 15, ⟪W d, Two.feat d (Y m)⟫ := by
    have g {n : V} (hn : ‖n‖ = 1) : -1 ≤ ⟪n, Y m⟫ := by
      have := (abs_le.mp (abs_real_inner_le_norm n (Y m))).1
      rw [hn, un] at this; linarith
    have h1 := C.cap s1 _ a1 b1 (g u1) (m1 m)
    have h2 := C.cap s2 _ a2 b2 (g u2) (m2 m)
    have h3 := C.cap s3 _ a3 b3 (g u3) (m3 m)
    have e : ∑ d ∈ Icc 1 15, ⟪W d, Two.feat d (Y m)⟫ = D.lin ⟪Y l, Y m⟫ + ∑ d ∈ Icc 1 15, D.u d s1 * Zonal.P d ⟪n1, Y m⟫ +
        ∑ d ∈ Icc 1 15, D.u d s2 * Zonal.P d ⟪n2, Y m⟫ + ∑ d ∈ Icc 1 15, D.u d s3 * Zonal.P d ⟪n3, Y m⟫ := by
      rw [TriData.lin, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun d _ => ?_
      simp only [W, inner_add_left, real_inner_smul_left]
      rw [Two.inner_feat d (un l) (un m), Two.inner_feat d u1 (un m), Two.inner_feat d u2 (un m), Two.inner_feat d u3 (un m)]
    rw [e]; linarith
  have inners := sum_le_sum fun m (_ : m ∈ ({l}ᶜ : Finset Label)) => inner m
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul] at inners
  rw [card] at inners
  -- the 24 other points
  have rest : 24 * D.z + ((‖Y l - Y i‖⁻¹ + D.lin ⟪Y l, Y i⟫) + (‖Y l - Y j‖⁻¹ + D.lin ⟪Y l, Y j⟫) +
      (‖Y l - Y k‖⁻¹ + D.lin ⟪Y l, Y k⟫)) ≤ ∑ m ∈ ({l}ᶜ : Finset Label), (‖Y l - Y m‖⁻¹ + D.lin ⟪Y l, Y m⟫) := by
    have sub : ({i, j, k} : Finset Label) ⊆ {l}ᶜ := by
      intro a; simp only [mem_insert, mem_singleton, mem_compl]
      rintro (rfl | rfl | rfl) <;> [exact li.symm; exact lj.symm; exact lk.symm]
    rw [← sum_sdiff sub, sum_insert (by simp [ij, ki.symm]), sum_insert (by simp [jk]), sum_singleton, ← add_assoc]
    have cd : (((({l}ᶜ : Finset Label) \ {i, j, k}).card : ℕ) : ℝ) = 24 := by
      rw [card_sdiff_of_subset sub, card_compl, card_singleton, Fintype.card_fin, card_insert_of_notMem (by simp [ij, ki.symm]),
        card_insert_of_notMem (by simp [jk]), card_singleton]; norm_num
    have low := sum_le_sum fun m (hm : m ∈ ({l}ᶜ : Finset Label) \ {i, j, k}) => by
      have lm : l ≠ m := by
        have := (mem_sdiff.mp hm).1; simp only [mem_compl, mem_singleton] at this; exact fun e => this e.symm
      have := C.rest ‖Y l - Y m‖ (sep l m lm).le (two l m)
      rw [← inner_eq_chord un] at this
      exact this
    rw [sum_const, nsmul_eq_mul, cd] at low
    linarith
  rw [sum_add_distrib] at rest
  simp only [sum_const_zero, add_zero] at E
  rw [TriData.base]
  linarith

theorem no_inner {D : TriData} (C : D.Cert) {Y : Config}
    (hy : admissible Y) (hu : energy Y ≤ U) (sep : ∀ i j, i ≠ j → 0.562 < chord Y i j) {l i j k : Label}
    (li : l ≠ i) (lj : l ≠ j) (lk : l ≠ k) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (plane : ∀ a b : Label, (a = i ∧ b = j) ∨ (a = j ∧ b = k) ∨ (a = k ∧ b = i) →
      ∃ (n : V) (s : ℝ), ‖n‖ = 1 ∧ 0.838 < s ∧ ⟪n, Y a⟫ = s ∧ ⟪n, Y b⟫ = s ∧ ∀ m, ⟪n, Y m⟫ ≤ s)
    {x y z : ℝ} (x0 : 0 < x) (y0 : 0 < y) (z0 : 0 < z) (e : Y l = x • Y i + y • Y j + z • Y k) : False := by
  obtain ⟨n1, s1, u1, h1, a1, b1, m1⟩ := plane i j (by simp)
  obtain ⟨n2, s2, u2, h2, a2, b2, m2⟩ := plane j k (by simp)
  obtain ⟨n3, s3, u3, h3, a3, b3, m3⟩ := plane k i (by simp)
  have un := hy.2
  -- heights are below 0.96
  have lt1 {n : V} {s : ℝ} {a b : Label} (hn : ‖n‖ = 1) (hs : 0.838 < s) (ab : a ≠ b) (na : ⟪n, Y a⟫ = s) (nb : ⟪n, Y b⟫ = s) :
      s ≤ 0.96 := by
    have h := real_inner_le_norm n (Y a + Y b)
    rw [hn, one_mul, inner_add_right, na, nb] at h
    have g := norm_add_sq_real (Y a) (Y b)
    have g' := norm_sub_sq_real (Y a) (Y b)
    rw [un, un] at g g'
    have d := sep a b ab
    rw [chord] at d
    nlinarith only [h, g, g', d, hs, norm_nonneg (Y a + Y b)]
  have t1 := lt1 u1 h1 ij a1 b1
  have t2 := lt1 u2 h2 jk a2 b2
  have t3 := lt1 u3 h3 ki a3 b3
  -- products of the corners
  have edge {n : V} {s : ℝ} {a b : Label} (hn : ‖n‖ = 1) (hs : 0.838 < s) (na : ⟪n, Y a⟫ = s) (nb : ⟪n, Y b⟫ = s) :
      0.404488 ≤ ⟪Y a, Y b⟫ := by
    have := edge_product_of_support hn (un a) (un b) (by norm_num) (hs.trans_eq na.symm) (hs.trans_eq nb.symm)
    norm_num at this ⊢; linarith
  have eij := edge u1 h1 a1 b1
  have ejk := edge u2 h2 a2 b2
  have eki := edge u3 h3 a3 b3
  have one (a : Label) : ⟪Y a, Y a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, un]; norm_num
  have sum1 : 1 ≤ x + y + z := by
    have := (norm_add_le (x • Y i + y • Y j) (z • Y k)).trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [← e, un, norm_smul, norm_smul, norm_smul, un, un, un, Real.norm_of_nonneg x0.le,
      Real.norm_of_nonneg y0.le, Real.norm_of_nonneg z0.le] at this
    linarith
  have dots (a : Label) : ⟪Y l, Y a⟫ = x * ⟪Y i, Y a⟫ + y * ⟪Y j, Y a⟫ + z * ⟪Y k, Y a⟫ := by
    rw [e]; simp only [inner_add_left, real_inner_smul_left]
  have ni : 0.404488 ≤ ⟪Y l, Y i⟫ := by rw [dots, one, real_inner_comm (Y i) (Y j)]; exact num_dot x0 y0 z0 sum1 eij eki
  have nj : 0.404488 ≤ ⟪Y l, Y j⟫ := by rw [dots, one, real_inner_comm (Y j) (Y k)]; linarith only [num_dot y0 z0 x0 (by linarith only [sum1]) ejk eij]
  have nk : 0.404488 ≤ ⟪Y l, Y k⟫ := by rw [dots, one, real_inner_comm (Y k) (Y i)]; linarith only [num_dot z0 x0 y0 (by linarith only [sum1]) eki ejk]
  have I1i := incidence C (un l) (un i) u1 h1.le t1 a1 (m1 l) (sep l i li) ni
  have I1j := incidence C (un l) (un j) u1 h1.le t1 b1 (m1 l) (sep l j lj) nj
  have I2j := incidence C (un l) (un j) u2 h2.le t2 a2 (m2 l) (sep l j lj) nj
  have I2k := incidence C (un l) (un k) u2 h2.le t2 b2 (m2 l) (sep l k lk) nk
  have I3k := incidence C (un l) (un k) u3 h3.le t3 a3 (m3 l) (sep l k lk) nk
  have I3i := incidence C (un l) (un i) u3 h3.le t3 b3 (m3 l) (sep l i li) ni
  have dep := hat_dependent (un l) (un i) (un j) (un k) I1i.1 I1j.1 I2k.1 e
  have pi := mul_pos x0 (perp_pos (un l) (un i) I1i.1)
  have pj := mul_pos y0 (perp_pos (un l) (un j) I1j.1)
  have pk := mul_pos z0 (perp_pos (un l) (un k) I2k.1)
  have hi := hat_norm (un l) (un i) I1i.1
  have hj := hat_norm (un l) (un j) I1j.1
  have hk := hat_norm (un l) (un k) I2k.1
  have g1 := hat_norm (un l) u1 I1i.2.1
  have g2 := hat_norm (un l) u2 I2j.2.1
  have g3 := hat_norm (un l) u3 I3k.2.1
  have six := six_le hi hj hk g1 g2 g3 pi pj pk dep
  have dep2 : (y * ‖perp (Y l) (Y j)‖) • hat (Y l) (Y j) + (z * ‖perp (Y l) (Y k)‖) • hat (Y l) (Y k) +
      (x * ‖perp (Y l) (Y i)‖) • hat (Y l) (Y i) = 0 := by rw [← dep]; abel
  have dep3 : (z * ‖perp (Y l) (Y k)‖) • hat (Y l) (Y k) + (x * ‖perp (Y l) (Y i)‖) • hat (Y l) (Y i) +
      (y * ‖perp (Y l) (Y j)‖) • hat (Y l) (Y j) = 0 := by rw [← dep]; abel
  have k12 := apart3 hi hj hk g1 g2 g3 pi pj pk dep I1i.2.2.2.1 I1j.2.2.2.1 I2j.2.2.2.1 I2k.2.2.2.1 I3k.2.2.2.1 I3i.2.2.2.1
  have k23 := apart3 hj hk hi g2 g3 g1 pj pk pi dep2 I2j.2.2.2.1 I2k.2.2.2.1 I3k.2.2.2.1 I3i.2.2.2.1 I1i.2.2.2.1 I1j.2.2.2.1
  have k31 := apart3 hk hi hj g3 g1 g2 pk pi pj dep3 I3k.2.2.2.1 I3i.2.2.2.1 I1i.2.2.2.1 I1j.2.2.2.1 I2j.2.2.2.1 I2k.2.2.2.1
  -- cross terms
  have crossb {n n' : V} {s s' : ℝ} {b : Label} (hn : ‖n‖ = 1) (hn' : ‖n'‖ = 1) (hs : 0.838 < s)
      (hs' : 0.838 < s') (sv : s ≤ 0.96) (sv' : s' ≤ 0.96) (nb : ⟪n, Y b⟫ = s) (nb' : ⟪n', Y b⟫ = s')
      (nl : ⟪n, Y l⟫ ≤ s) (nl' : ⟪n', Y l⟫ ≤ s') (mm : ⟪Y l, n⟫ ^ 2 < 1) (mm' : ⟪Y l, n'⟫ ^ 2 < 1)
      (lo : -0.3 ≤ ⟪Y l, n⟫) (lo' : -0.3 ≤ ⟪Y l, n'⟫) (kk : ⟪hat (Y l) n, hat (Y l) n'⟫ ≤ 0.26) :
      (D.w s + D.w s') / 2 ≤ D.two s s' ⟪n, n'⟫ := by
    have lowp := edge_product_of_support (un b) hn hn' (h := 0.838) (by norm_num)
      (by rw [real_inner_comm, nb]; exact hs) (by rw [real_inner_comm, nb']; exact hs')
    refine C.cross s s' _ hs.le sv hs'.le sv' (by norm_num at lowp ⊢; linarith) ?_
    exact normals_close (un l) hn hn' mm mm' lo lo' (by rw [real_inner_comm]; exact nl) (by rw [real_inner_comm]; exact nl') hs.le hs'.le kk
  have c12 := crossb u1 u2 h1 h2 t1 t2 b1 a2 (m1 l) (m2 l) I1i.2.1 I2j.2.1 I1i.2.2.1 I2j.2.2.1 k12
  have c23 := crossb u2 u3 h2 h3 t2 t3 b2 a3 (m2 l) (m3 l) I2j.2.1 I3k.2.1 I2j.2.2.1 I3k.2.2.1 k23
  have c31 := crossb u3 u1 h3 h1 t3 t1 b3 a1 (m3 l) (m1 l) I3k.2.1 I1i.2.1 I3k.2.2.1 I1i.2.2.1 k31
  have bound := energy_bound C hy sep li lj lk ij jk ki u1 u2 u3 h1.le t1 h2.le t2 h3.le t3 m1 m2 m3
  have q1 := I1i.2.2.2.2; have q2 := I1j.2.2.2.2; have q3 := I2j.2.2.2.2
  have q4 := I2k.2.2.2.2; have q5 := I3k.2.2.2.2; have q6 := I3i.2.2.2.2
  have six' := mul_le_mul_of_nonneg_left six C.c0
  linarith

/-- A15 for a configuration of small energy with the separation and the support height. -/
theorem facial {D : TriData} (C : D.Cert) {Y : Config}
    (hy : admissible Y) (hu : energy Y ≤ U) (sep : ∀ i j, i ≠ j → 0.562 < chord Y i j) (cap : Cap Y 0.838)
    (A : Faceted Y) : faces A.mask ⊆ A.tiles := by
  intro s member
  obtain ⟨sz, adj⟩ := mem_filter.mp member
  obtain ⟨i, j, k, ij, ik, jk, rfl⟩ := card_eq_three.mp (mem_powersetCard.mp sz).2
  have cy : triangle A.mask i j k := ⟨ij, jk, ik.symm, adj i (by simp) j (by simp) ij,
    adj j (by simp) k (by simp) jk, adj k (by simp) i (by simp) ik.symm⟩
  have cap' : ∀ n : V, ‖n‖ = 1 → ∃ i, 0.798 < ⟪n, Y i⟫ := fun n hn =>
    let ⟨i, hi⟩ := cap n hn; ⟨i, by linarith⟩
  refine A.cycle_tile hy cap' cy ?_
  intro l il jl kl x y z x0 y0 z0 e
  have plane {a b : Label} (ab : adjacent A.mask a b = true) :
      ∃ (n : V) (s : ℝ), ‖n‖ = 1 ∧ 0.838 < s ∧ ⟪n, Y a⟫ = s ∧ ⟪n, Y b⟫ = s ∧ ∀ m, ⟪n, Y m⟫ ≤ s := by
    obtain ⟨_, t, ht, ta, tb⟩ := (A.edge a b).mp ab
    obtain ⟨n, s, hn, hs, on, le⟩ := A.tile_plane cap ht
    exact ⟨n, s, hn, hs, on a ta, on b tb, le⟩
  refine no_inner C hy hu sep il.symm jl.symm kl.symm ij jk ik.symm ?_ x0 y0 z0 e
  rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact plane cy.2.2.2.1
  · exact plane cy.2.2.2.2.1
  · exact plane cy.2.2.2.2.2

/-- The cap of S19 in the form which the lemmas on the hull use. -/
theorem cap_of_S19 (h19 : S19) {Y : Config} (hy : minimizes Y) : Cap Y 0.829 :=
  fun n hn => (h19 Y hy n hn).imp fun _ h => lt_trans (by norm_num) h

theorem S15_of {D : TriData} (C : D.Cert) (h07 : S07) (h19 : S19) : S15 := by
  intro Y hy A
  obtain ⟨e, sep⟩ := h07 Y hy
  exact facial C hy.1 e.le sep (h19 Y hy) A

end
end T28.Fan
