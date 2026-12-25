import T28.RefPoint
import T28.RefCheck
import T28.Interface
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Existence, uniqueness and enclosure of the critical point of the reference family, from the checks of
`T28/RefCheck.lean`. The energy is strongly convex on the box `Q₀`, and its gradient at the stored centre is tiny. -/

namespace T28.Ref
open Set Filter CAP CAP.Interval
open scoped Topology
set_option exponentiation.threshold 1000
noncomputable section

/-- The energy of the family with its derivatives of order at most two. -/
def E (p : P4) : J ℝ := jsum realO (fun i => jsum realO (pairR p i) 28) 28

theorem has_benergy {q B : ℕ} {e : Env Ball} {p : P4} (he : EnvRel q B e p) : Has q B (benergy (ballO q B) e) E p :=
  has_energy he 28

/-- The box of `Critical`. -/
def qlo : P4 := ![-727 / 1000, 262 / 1000, 334 / 1000, 116 / 1000]
def qhi : P4 := ![-726 / 1000, 263 / 1000, 335 / 1000, 117 / 1000]
abbrev InQ (p : P4) : Prop := p ∈ Icc qlo qhi

theorem inQ_iff {p : P4} : InQ p ↔ (p 0 ∈ Icc (-727 / 1000 : ℝ) (-726 / 1000) ∧ p 1 ∈ Icc (262 / 1000 : ℝ) (263 / 1000)) ∧
    p 2 ∈ Icc (334 / 1000 : ℝ) (335 / 1000) ∧ p 3 ∈ Icc (116 / 1000 : ℝ) (117 / 1000) := by
  simp only [InQ, mem_Icc, Pi.le_def, Fin.forall_fin_succ, qlo, qhi]
  simp [Fin.succ]
  tauto

theorem wide_rel {p : P4} (h : InQ p) : EnvRel pr bi envWide p := by
  obtain ⟨⟨⟨a1, a2⟩, b1, b2⟩, ⟨c1, c2⟩, d1, d2⟩ := inQ_iff.mp h
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
  · refine abs_le.mpr ⟨?_, ?_⟩ <;> norm_num [envWide, wideA, bi, pr] <;> linarith
  · refine abs_le.mpr ⟨?_, ?_⟩ <;> norm_num [envWide, wideB, bi, pr] <;> linarith
  · refine abs_le.mpr ⟨?_, ?_⟩ <;> norm_num [envWide, wideC, bi, pr] <;> linarith
  · refine abs_le.mpr ⟨?_, ?_⟩ <;> norm_num [envWide, wideD, bi, pr] <;> linarith

structure Wide (p : P4) : Prop where
  smooth : Smooth E p
  a : |(E p).a| < 21
  b : |(E p).b| < 21
  c : |(E p).c| < 21
  d : |(E p).d| < 21
  aa : 40 < (E p).aa
  ab : -10 < (E p).ab ∧ (E p).ab < 0
  ac : -63 < (E p).ac ∧ (E p).ac < -55
  ad : -11 < (E p).ad ∧ (E p).ad < -1
  bb : 134 < (E p).bb
  bc : -3 < (E p).bc ∧ (E p).bc < 4
  bd : -64 < (E p).bd ∧ (E p).bd < -56
  cc : 174 < (E p).cc
  cd : 40 < (E p).cd ∧ (E p).cd < 56
  dd : 122 < (E p).dd

private theorem iv {q B : ℕ} {x : Ball} {r l' h' : ℝ} {l h : ℕ} (c : ivQ q B x l h = true) (hx : FEnc q B x r)
    (e1 : (l : ℝ) - 1000 = l') (e2 : (h : ℝ) - 1000 = h') : l' < r ∧ r < h' := by
  subst e1 e2; exact ivQ_sound c hx

theorem wide {p : P4} (h : InQ p) : Wide p := by
  have H : Has pr bi (benergy ops envWide) E p := has_benergy (wide_rel h)
  have c := wide_ok
  simp only [wideCheck, Bool.and_eq_true] at c
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩, c12⟩, c13⟩, c14⟩ := c
  refine ⟨H.smooth c0, ?_, ?_, ?_, ?_, (iv c5 H.rel.aa rfl rfl).1.trans_eq' ?_, iv c6 H.rel.ab ?_ ?_, iv c7 H.rel.ac ?_ ?_,
    iv c8 H.rel.ad ?_ ?_, (iv c9 H.rel.bb rfl rfl).1.trans_eq' ?_, iv c10 H.rel.bc ?_ ?_, iv c11 H.rel.bd ?_ ?_,
    (iv c12 H.rel.cc rfl rfl).1.trans_eq' ?_, iv c13 H.rel.cd ?_ ?_, (iv c14 H.rel.dd rfl rfl).1.trans_eq' ?_⟩
  · simpa using absQ_sound one_pos c1 H.rel.a
  · simpa using absQ_sound one_pos c2 H.rel.b
  · simpa using absQ_sound one_pos c3 H.rel.c
  · simpa using absQ_sound one_pos c4 H.rel.d
  all_goals norm_num

theorem mono_ray {f : ℝ → ℝ} (h : ∀ x ∈ Icc (0:ℝ) 1, ∃ d, HasDerivAt f d x ∧ 0 ≤ d) : MonotoneOn f (Icc (0:ℝ) 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
  · obtain ⟨d, hd, _⟩ := h x hx
    exact hd.continuousAt.continuousWithinAt
  · rw [interior_Icc] at hx
    obtain ⟨d, hd, _⟩ := h x (Ioo_subset_Icc_self hx)
    exact hd.differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at hx
    obtain ⟨d, hd, h0⟩ := h x (Ioo_subset_Icc_self hx)
    rw [hd.deriv]; exact h0

private theorem ray_estimate (f g H : ℝ → ℝ) (L : ℝ)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (H t) t)
    (hL : ∀ t ∈ Icc (0:ℝ) 1, L ≤ H t) : f 0 + g 0 + L/2 ≤ f 1 ∧ L ≤ g 1 - g 0 := by
  have h0 : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have m : MonotoneOn (fun t => g t-t*L) (Icc (0:ℝ) 1) := by
    apply mono_ray
    intro t ht
    refine ⟨H t-L, ?_, sub_nonneg.mpr (hL t ht)⟩
    exact ((hg t ht).fun_sub ((hasDerivAt_id' t).mul_const L)).congr_deriv (by ring)
  have b (t) (ht : t ∈ Icc (0:ℝ) 1) : g 0+t*L ≤ g t := by
    have e := m h0 ht ht.1
    change g 0-0*L ≤ g t-t*L at e
    linarith
  have n : MonotoneOn (fun t => f t-t*g 0-t^2*(L/2)) (Icc (0:ℝ) 1) := by
    apply mono_ray
    intro t ht
    refine ⟨g t-g 0-t*L, ?_, by linarith [b t ht]⟩
    apply (HasDerivAt.fun_sub ((hf t ht).fun_sub ((hasDerivAt_id' t).mul_const (g 0))) (((hasDerivAt_id' t).pow 2).mul_const (L/2))).congr_deriv
    norm_num <;> ring
  have e := n h0 h1 zero_le_one
  change f 0-0*g 0-0^2*(L/2) ≤ f 1-1*g 0-1^2*(L/2) at e
  constructor <;> linarith [b 1 h1]

/-- The derivative of the energy in a direction. -/
def slope (p e : P4) : ℝ := (E p).a * e 0 + (E p).b * e 1 + (E p).c * e 2 + (E p).d * e 3
def nsq (e : P4) : ℝ := e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2 + e 3 ^ 2

/-- The second derivative is at least 8 in every direction. -/
theorem convex_bound {p : P4} (w : Wide p) (x y z u : ℝ) : 8 * (x ^ 2 + y ^ 2 + z ^ 2 + u ^ 2) ≤
    ((E p).aa * x + (E p).ab * y + (E p).ac * z + (E p).ad * u) * x +
    ((E p).ab * x + (E p).bb * y + (E p).bc * z + (E p).bd * u) * y +
    ((E p).ac * x + (E p).bc * y + (E p).cc * z + (E p).cd * u) * z +
    ((E p).ad * x + (E p).bd * y + (E p).cd * z + (E p).dd * u) * u := by
  obtain ⟨-, -, -, -, -, h1, ⟨h2, k2⟩, ⟨h3, k3⟩, ⟨h4, k4⟩, h5, ⟨h6, k6⟩, ⟨h7, k7⟩, h8, ⟨h9, k9⟩, h10⟩ := w
  generalize (E p).aa = aa at *
  generalize (E p).ab = ab at *
  generalize (E p).ac = ac at *
  generalize (E p).ad = ad at *
  generalize (E p).bb = bb at *
  generalize (E p).bc = bc at *
  generalize (E p).bd = bd at *
  generalize (E p).cc = cc at *
  generalize (E p).cd = cd at *
  generalize (E p).dd = dd at *
  have m1 := mul_nonneg (sub_pos.mpr h1).le (sq_nonneg x)
  have m2 := mul_nonneg (sub_pos.mpr h5).le (sq_nonneg y)
  have m3 := mul_nonneg (sub_pos.mpr h8).le (sq_nonneg z)
  have m4 := mul_nonneg (sub_pos.mpr h10).le (sq_nonneg u)
  have o1 := mul_nonneg (sub_pos.mpr h2).le (sq_nonneg (1 / 5 * x + y))
  have o2 := mul_nonneg (sub_pos.mpr k2).le (sq_nonneg (1 / 5 * x - y))
  have o3 := mul_nonneg (sub_pos.mpr h3).le (sq_nonneg (1 / 2 * x + z))
  have o4 := mul_nonneg (sub_pos.mpr k3).le (sq_nonneg (1 / 2 * x - z))
  have o5 := mul_nonneg (sub_pos.mpr h4).le (sq_nonneg (7 / 20 * x + u))
  have o6 := mul_nonneg (sub_pos.mpr k4).le (sq_nonneg (7 / 20 * x - u))
  have o7 := mul_nonneg (sub_pos.mpr h6).le (sq_nonneg (13 / 5 * y + z))
  have o8 := mul_nonneg (sub_pos.mpr k6).le (sq_nonneg (13 / 5 * y - z))
  have o9 := mul_nonneg (sub_pos.mpr h7).le (sq_nonneg (9 / 5 * y + u))
  have o10 := mul_nonneg (sub_pos.mpr k7).le (sq_nonneg (9 / 5 * y - u))
  have o11 := mul_nonneg (sub_pos.mpr h9).le (sq_nonneg (7 / 10 * z + u))
  have o12 := mul_nonneg (sub_pos.mpr k9).le (sq_nonneg (7 / 10 * z - u))
  have s1 := sq_nonneg (x - 20 / 109 * y - 236 / 109 * z - 24 / 109 * u)
  have s2 := sq_nonneg (y - 11255 / 91323 * z - 7400 / 10147 * u)
  have s3 := sq_nonneg (z + 163114380 / 130818343 * u)
  have s4 := sq_nonneg u
  nlinarith only [m1, m2, m3, m4, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, s1, s2, s3, s4]

theorem estimates {p r : P4} (h : InQ p) (k : InQ r) :
    (E p).v + slope p (r - p) + 4 * nsq (r - p) ≤ (E r).v ∧ 8 * nsq (r - p) ≤ slope r (r - p) - slope p (r - p) := by
  have q (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : InQ (fun k => p k + u * (r - p) k) := by
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have h1 := h.1 i
      have k1 := k.1 i
      show qlo i ≤ p i + u * (r i - p i)
      nlinarith [hu.1, hu.2]
    · have h1 := h.2 i
      have k1 := k.2 i
      show p i + u * (r i - p i) ≤ qhi i
      nlinarith [hu.1, hu.2]
  have line (c d u : ℝ) : HasDerivAt (fun u => c + u * d) d u :=
    (((hasDerivAt_id' u).mul_const d).const_add c).congr_deriv (one_mul d)
  have D (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :=
    (wide (q u hu)).smooth (fun u k => p k + u * (r - p) k) (r - p) u rfl fun k => line _ _ _
  have t := ray_estimate (fun u => (E fun k => p k + u * (r - p) k).v)
    (fun u => slope (fun k => p k + u * (r - p) k) (r - p)) _ (8 * nsq (r - p))
    (fun u hu => (D u hu).1)
    (fun u hu => ((((D u hu).2.1.mul_const _).fun_add ((D u hu).2.2.1.mul_const _)).fun_add
      ((D u hu).2.2.2.1.mul_const _)).fun_add ((D u hu).2.2.2.2.mul_const _))
    (fun u hu => convex_bound (wide (q u hu)) _ _ _ _)
  have e0 : (fun k => p k + 0 * (r - p) k) = p := by funext k; simp
  have e1 : (fun k => p k + 1 * (r - p) k) = r := by funext k; simp
  simp only [e0, e1] at t
  exact ⟨by linarith [t.1], t.2⟩

theorem F_eqE (p : P4) : F (p 0) (p 1) (p 2) (p 3) = (E p).v := F_eq p

private theorem deriv_k {p : P4} (h : InQ p) (k : Fin 4) :
    HasDerivAt (fun t => (E (Function.update p k t)).v) (slope p (Pi.single k 1)) (p k) := by
  refine ((wide h).smooth (fun t => Function.update p k t) (Pi.single k 1) (p k) (Function.update_eq_self k p) fun j => ?_).1
  by_cases e : j = k
  · subst e
    simp only [Function.update_self, Pi.single_eq_same]
    exact hasDerivAt_id' _
  · simp only [Function.update_of_ne e, Pi.single_eq_of_ne e]
    exact hasDerivAt_const _ _

private theorem slope0 (p : P4) : slope p (Pi.single 0 1) = (E p).a := by simp [slope]
private theorem slope1 (p : P4) : slope p (Pi.single 1 1) = (E p).b := by simp [slope]
private theorem slope2 (p : P4) : slope p (Pi.single 2 1) = (E p).c := by simp [slope]
private theorem slope3 (p : P4) : slope p (Pi.single 3 1) = (E p).d := by simp [slope]

/-- The gradient vanishes. -/
def Zero (p : P4) : Prop := (E p).a = 0 ∧ (E p).b = 0 ∧ (E p).c = 0 ∧ (E p).d = 0

theorem critical_iff {p : P4} : Critical (p 0) (p 1) (p 2) (p 3) ↔ InQ p ∧ Zero p := by
  have f0 (t : ℝ) : F t (p 1) (p 2) (p 3) = (E (Function.update p 0 t)).v := by rw [← F_eqE]; simp
  have f1 (t : ℝ) : F (p 0) t (p 2) (p 3) = (E (Function.update p 1 t)).v := by rw [← F_eqE]; simp
  have f2 (t : ℝ) : F (p 0) (p 1) t (p 3) = (E (Function.update p 2 t)).v := by rw [← F_eqE]; simp
  have f3 (t : ℝ) : F (p 0) (p 1) (p 2) t = (E (Function.update p 3 t)).v := by rw [← F_eqE]; simp
  have D (h : InQ p) : HasDerivAt (fun t => F t (p 1) (p 2) (p 3)) (E p).a (p 0) ∧
      HasDerivAt (fun t => F (p 0) t (p 2) (p 3)) (E p).b (p 1) ∧
      HasDerivAt (fun t => F (p 0) (p 1) t (p 3)) (E p).c (p 2) ∧ HasDerivAt (fun t => F (p 0) (p 1) (p 2) t) (E p).d (p 3) := by
    simp only [f0, f1, f2, f3]
    exact ⟨slope0 p ▸ deriv_k h 0, slope1 p ▸ deriv_k h 1, slope2 p ▸ deriv_k h 2, slope3 p ▸ deriv_k h 3⟩
  constructor
  · rintro ⟨h1, h2, h3, h4, k1, k2, k3, k4⟩
    have h : InQ p := inQ_iff.mpr ⟨⟨h1, h2⟩, h3, h4⟩
    obtain ⟨d1, d2, d3, d4⟩ := D h
    exact ⟨h, d1.unique k1, d2.unique k2, d3.unique k3, d4.unique k4⟩
  · rintro ⟨h, k1, k2, k3, k4⟩
    obtain ⟨d1, d2, d3, d4⟩ := D h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := inQ_iff.mp h
    exact ⟨h1, h2, h3, h4, k1 ▸ d1, k2 ▸ d2, k3 ▸ d3, k4 ▸ d4⟩

theorem nsq_zero {e : P4} (h : nsq e ≤ 0) : e = 0 := by
  unfold nsq at h
  have h0 := sq_nonneg (e 0)
  have h1 := sq_nonneg (e 1)
  have h2 := sq_nonneg (e 2)
  have h3 := sq_nonneg (e 3)
  funext k
  fin_cases k
  · exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith : e 0 ^ 2 = 0)
  · exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith : e 1 ^ 2 = 0)
  · exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith : e 2 ^ 2 = 0)
  · exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith : e 3 ^ 2 = 0)

theorem zero_unique {p r : P4} (h : InQ p) (hz : Zero p) (k : InQ r) (kz : Zero r) : r = p := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  obtain ⟨k1, k2, k3, k4⟩ := kz
  have e := (estimates h k).2
  simp only [slope, h1, h2, h3, h4, k1, k2, k3, k4, zero_mul, add_zero, sub_zero] at e
  exact sub_eq_zero.mp (nsq_zero (by linarith))

/-- The parameters as a point. -/
def P (a b c d : ℝ) : P4 := ![a, b, c, d]

theorem critical_P {a b c d : ℝ} : Critical a b c d ↔ InQ (P a b c d) ∧ Zero (P a b c d) := critical_iff (p := P a b c d)

theorem critical_unique {a b c d a' b' c' d' : ℝ} (h : Critical a b c d) (k : Critical a' b' c' d') :
    a' = a ∧ b' = b ∧ c' = c ∧ d' = d := by
  obtain ⟨h1, h2⟩ := critical_P.mp h
  obtain ⟨k1, k2⟩ := critical_P.mp k
  have e := zero_unique h1 h2 k1 k2
  exact ⟨congrFun e 0, congrFun e 1, congrFun e 2, congrFun e 3⟩

/-! ## The centre -/

def seeds : Fin 4 → ℕ := ![seedA, seedB, seedC, seedD]
/-- The stored centre. -/
def ctr : P4 := fun k => ((seeds k : ℝ) - bi) / 2 ^ pr

theorem ctr_margin : (∀ k, qlo k + 1 / 100000 < ctr k) ∧ ∀ k, ctr k + 1 / 100000 < qhi k := by
  constructor <;> intro k <;> fin_cases k <;>
    norm_num [ctr, seeds, qlo, qhi, seedA, seedB, seedC, seedD, pr, bi]

theorem seed_rel {r : ℕ} {p : P4} (h : ∀ k, |p k - ctr k| * 2 ^ pr ≤ r) :
    EnvRel pr bi ⟨(seedA, r, true), (seedB, r, true), (seedC, r, true), (seedD, r, true)⟩ p := by
  have key (k : Fin 4) : |p k * 2 ^ pr - ((seeds k : ℝ) - bi)| ≤ r := by
    have e : p k * 2 ^ pr - ((seeds k : ℝ) - bi) = (p k - ctr k) * 2 ^ pr := by
      rw [ctr, sub_mul, div_mul_cancel₀ _ (by positivity)]
    rw [e, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 ^ pr)]
    exact h k
  exact ⟨fun _ => key 0, fun _ => key 1, fun _ => key 2, fun _ => key 3⟩

/-- `2 ^ (-364)`. -/
def ep : ℝ := 1 / 2 ^ 364

theorem mid_slope : |(E ctr).a| < ep ∧ |(E ctr).b| < ep ∧ |(E ctr).c| < ep ∧ |(E ctr).d| < ep := by
  have H : Has pr bi (benergy ops envMid) E ctr := has_benergy (seed_rel (r := 0) fun k => by simp)
  have c := mid_ok
  simp only [midCheck, Bool.and_eq_true] at c
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := c
  have e : ((1 : ℕ) : ℝ) / ((37576681324381331646231689548629392438010920782533117931316655544515344401833735095419183974156299248510959616 : ℕ) : ℝ) = ep := by
    norm_num [ep]
  exact ⟨e ▸ absQ_sound (by norm_num) c1 H.rel.a, e ▸ absQ_sound (by norm_num) c2 H.rel.b,
    e ▸ absQ_sound (by norm_num) c3 H.rel.c, e ▸ absQ_sound (by norm_num) c4 H.rel.d⟩

private theorem slope_abs {p e : P4} {M : ℝ} (h0 : |(E p).a| ≤ M) (h1 : |(E p).b| ≤ M) (h2 : |(E p).c| ≤ M)
    (h3 : |(E p).d| ≤ M) : |slope p e| ≤ M * (|e 0| + |e 1| + |e 2| + |e 3|) := by
  have key {x y : ℝ} (h : |x| ≤ M) : |x * y| ≤ M * |y| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  unfold slope
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_
  linarith [key h0 (y := e 0), key h1 (y := e 1), key h2 (y := e 2), key h3 (y := e 3)]

theorem exists_zero : ∃ p : P4, InQ p ∧ Zero p ∧ ∀ k, |p k - ctr k| ≤ ep := by
  obtain ⟨m1, m2⟩ := ctr_margin
  have eps : 0 < ep := by unfold ep; positivity
  have epl : ep < 1 / 1000000 := by norm_num [ep]
  have hs : InQ ctr := ⟨fun k => by linarith [m1 k], fun k => by linarith [m2 k]⟩
  have half (p q : P4) (hp : InQ p) (hq : InQ q) : (E p).v - (E q).v ≤ 84 * dist p q := by
    have e := (estimates hp hq).1
    have w := wide hp
    have d (k : Fin 4) : |(q - p) k| ≤ dist p q := by
      rw [dist_comm, Pi.sub_apply, ← Real.dist_eq]; exact dist_le_pi_dist q p k
    have s := slope_abs (e := q - p) w.a.le w.b.le w.c.le w.d.le
    have n : 0 ≤ nsq (q - p) := by unfold nsq; positivity
    linarith [neg_abs_le (slope p (q - p)), d 0, d 1, d 2, d 3]
  have cont : ContinuousOn (fun p : P4 => (E p).v) (Icc qlo qhi) := by
    have l : LipschitzOnWith 84 (fun p : P4 => (E p).v) (Icc qlo qhi) := by
      refine LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_
      rw [Real.dist_eq]
      have h1 := half p q hp hq
      have h2 := half q p hq hp
      rw [dist_comm] at h2
      show |(E p).v - (E q).v| ≤ 84 * dist p q
      exact abs_le.mpr ⟨by linarith, h1⟩
    exact l.continuousOn
  obtain ⟨p, hp, hmin⟩ := (isCompact_Icc : IsCompact (Icc qlo qhi)).exists_isMinOn ⟨ctr, hs⟩ cont
  have low : (E p).v ≤ (E ctr).v := isMinOn_iff.mp hmin ctr hs
  have e := (estimates hs hp).1
  have g := mid_slope
  have close : ∀ k, |p k - ctr k| ≤ ep := by
    have a1 := slope_abs (e := p - ctr) g.1.le g.2.1.le g.2.2.1.le g.2.2.2.le
    have a2 := neg_abs_le (slope ctr (p - ctr))
    have key : 4 * nsq (p - ctr) ≤ ep * (|(p - ctr) 0| + |(p - ctr) 1| + |(p - ctr) 2| + |(p - ctr) 3|) := by linarith
    unfold nsq at key
    rw [← sq_abs ((p - ctr) 0), ← sq_abs ((p - ctr) 1), ← sq_abs ((p - ctr) 2), ← sq_abs ((p - ctr) 3)] at key
    have n0 := abs_nonneg ((p - ctr) 0)
    have n1 := abs_nonneg ((p - ctr) 1)
    have n2 := abs_nonneg ((p - ctr) 2)
    have n3 := abs_nonneg ((p - ctr) 3)
    have r0 : |p 0 - ctr 0| = |(p - ctr) 0| := rfl
    have r1 : |p 1 - ctr 1| = |(p - ctr) 1| := rfl
    have r2 : |p 2 - ctr 2| = |(p - ctr) 2| := rfl
    have r3 : |p 3 - ctr 3| = |(p - ctr) 3| := rfl
    have all : |(p - ctr) 0| ≤ ep ∧ |(p - ctr) 1| ≤ ep ∧ |(p - ctr) 2| ≤ ep ∧ |(p - ctr) 3| ≤ ep := by
      generalize |(p - ctr) 0| = x at *
      generalize |(p - ctr) 1| = y at *
      generalize |(p - ctr) 2| = z at *
      generalize |(p - ctr) 3| = u at *
      have s : (x + y + z + u) ^ 2 ≤ 4 * (x ^ 2 + y ^ 2 + z ^ 2 + u ^ 2) := by
        nlinarith only [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (x - u), sq_nonneg (y - z), sq_nonneg (y - u), sq_nonneg (z - u)]
      have t : x + y + z + u ≤ ep := by
        by_contra! hn
        have h0 : 0 < x + y + z + u := eps.trans hn
        nlinarith only [mul_pos h0 (sub_pos.mpr hn), s, key]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    intro k
    fin_cases k
    · exact r0 ▸ all.1
    · exact r1 ▸ all.2.1
    · exact r2 ▸ all.2.2.1
    · exact r3 ▸ all.2.2.2
  have flat (k : Fin 4) : slope p (Pi.single k 1) = 0 := by
    have lm : IsLocalMin (fun t => (E (Function.update p k t)).v) (p k) := by
      have c := abs_le.mp (close k)
      have n : ∀ᶠ t in 𝓝 (p k), t ∈ Icc (qlo k) (qhi k) :=
        Icc_mem_nhds (by linarith [c.1, m1 k]) (by linarith [c.2, m2 k])
      refine n.mono fun t ht => ?_
      have : (E p).v ≤ (E (Function.update p k t)).v := by
        refine isMinOn_iff.mp hmin _ ⟨fun j => ?_, fun j => ?_⟩
        · by_cases h : j = k
          · subst h; rw [Function.update_self]; exact ht.1
          · rw [Function.update_of_ne h]; exact hp.1 j
        · by_cases h : j = k
          · subst h; rw [Function.update_self]; exact ht.2
          · rw [Function.update_of_ne h]; exact hp.2 j
      simpa only [Function.update_eq_self] using this
    exact lm.hasDerivAt_eq_zero (deriv_k hp k)
  exact ⟨p, hp, ⟨(slope0 p).symm.trans (flat 0), (slope1 p).symm.trans (flat 1), (slope2 p).symm.trans (flat 2),
    (slope3 p).symm.trans (flat 3)⟩, close⟩

theorem exists_critical : ∃ a b c d, Critical a b c d := by
  obtain ⟨p, h, z, -⟩ := exists_zero
  exact ⟨p 0, p 1, p 2, p 3, critical_iff.mpr ⟨h, z⟩⟩

/-! ## Digits -/

/-- The small box contains the critical point. -/
theorem near_env {p : P4} (h : InQ p) (z : Zero p) : EnvRel pr bi envNear p := by
  obtain ⟨r, h', z', close⟩ := exists_zero
  obtain rfl := zero_unique h z h' z'
  refine seed_rel fun k => (mul_le_mul_of_nonneg_right (close k) (by positivity)).trans ?_
  norm_num [ep, pr]

/-- The digits of the critical point and of its energy. -/
theorem digits {a b c d : ℝ} (h : Critical a b c d) : a0 < a ∧ a < a0 + 1 / 10 ^ 100 ∧ b0 < b ∧ b < b0 + 1 / 10 ^ 100 ∧
    c0 < c ∧ c < c0 + 1 / 10 ^ 100 ∧ d0 < d ∧ d < d0 + 1 / 10 ^ 100 ∧
    e0 < F a b c d ∧ F a b c d < e0 + 1 / 10 ^ 100 := by
  have c' := digit_ok
  simp only [digitCheck, Bool.and_eq_true] at c'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9, c10⟩ := c'
  obtain ⟨q, z⟩ := critical_P.mp h
  have N := near_env q z
  have H : FEnc pr bi (benergy ops envNear).v (E (P a b c d)).v := (has_benergy N).rel.v
  rw [← F_eqE] at H
  change FEnc pr bi _ (F a b c d) at H
  have pos : 0 < (10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℕ) := by norm_num
  have l1 := gtQ_sound pos c1 (negB_sound N.a)
  have l2 := ltQ_sound pos c2 (negB_sound N.a)
  have l3 := gtQ_sound pos c3 N.b
  have l4 := ltQ_sound pos c4 N.b
  have l5 := gtQ_sound pos c5 N.c
  have l6 := ltQ_sound pos c6 N.c
  have l7 := gtQ_sound pos c7 N.d
  have l8 := ltQ_sound pos c8 N.d
  have l9 := gtQ_sound pos c9 H
  have l10 := ltQ_sound pos c10 H
  change _ < -a at l1
  change -a < _ at l2
  refine ⟨lt_of_eq_of_lt ?_ (neg_lt.mp l2), lt_of_lt_of_eq (lt_neg.mp l1) ?_, lt_of_eq_of_lt ?_ l3, lt_of_lt_of_eq l4 ?_, lt_of_eq_of_lt ?_ l5,
    lt_of_lt_of_eq l6 ?_, lt_of_eq_of_lt ?_ l7, lt_of_lt_of_eq l8 ?_, lt_of_eq_of_lt ?_ l9, lt_of_lt_of_eq l10 ?_⟩ <;>
    norm_num [a0, b0, c0, d0, e0]

end
end T28.Ref
