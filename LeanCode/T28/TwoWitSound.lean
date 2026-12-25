import T28.TwoWit
import T28.TwoPairScal

/-! Meaning of the tests of `TwoWit.lean`: a pair with two special points whose losses `J` have a nonnegative sum. -/
noncomputable section
namespace T28.Two
open Finset Zonal
open scoped RealInnerProductSpace

theorem jO_rel (X : ℤ) (w : Wit) (C0 E1 E2 E3 : ℤ) :
    QRel X (jO (pk X) w C0 E1 E2 E3) fun x => jO (at' x) w C0 E1 E2 E3 := by
  constructor <;> simp only [jO] <;> rel

/-- The loss. -/
def lossv (D : PairData) (w : Wit) (x : ℝ) : ℝ := (w.j0 + w.j1 * x + w.j2 * x ^ 2 + w.j3 * x ^ 3) / D.S

def jr (w : Wit) (r s C0 E1 E2 E3 : ℝ) : ℝ := qv (jO (at' r) w 0 0 0 0) s +
  -2199023255552 * r ^ 3 * (C0 * (8 * w.j0 + 4 * w.j1 * (2 - r ^ 2 - s ^ 2) + 2 * w.j2 * (2 - r ^ 2 - s ^ 2) ^ 2 + w.j3 * (2 - r ^ 2 - s ^ 2) ^ 3) +
    E1 * (-8 * w.j1 - 8 * w.j2 * (2 - r ^ 2 - s ^ 2) - 6 * w.j3 * (2 - r ^ 2 - s ^ 2) ^ 2) +
    E2 * (8 * w.j2 + 12 * w.j3 * (2 - r ^ 2 - s ^ 2)) + E3 * (-8 * w.j3))

theorem jO_value (w : Wit) (C0 E1 E2 E3 : ℤ) (r s : ℝ) :
    qv (jO (at' r) w C0 E1 E2 E3) s = jr w r s C0 E1 E2 E3 := by
  simp only [jr, qv, jO, at', ev_cons, ev_nil]
  push_cast
  ring

theorem jr_lin (w : Wit) (r s C0 E1 E2 E3 : ℝ) : jr w r s C0 E1 E2 E3 =
    C0 * jr w r s 1 0 0 0 + E1 * jr w r s 0 1 0 0 + E2 * jr w r s 0 0 1 0 + E3 * jr w r s 0 0 0 1 := by
  simp only [jr, qv, jO, at', ev_cons, ev_nil]
  push_cast
  ring

theorem jr_t (D : PairData) (hS : (D.S : ℝ) ≠ 0) (w : Wit) (r s t : ℝ) : jr w r s 1 t (t ^ 2) (t ^ 3) =
    -4 * 4398046511104 * r ^ 3 * (D.S * lossv D w (1 - t - (r ^ 2 + s ^ 2) / 2)) := by
  rw [lossv, mul_div_cancel₀ _ hS]
  simp only [jr, qv, jO, at', ev_cons, ev_nil]
  push_cast
  ring

/-- The layer of the loss over the reals. -/
def lossR (D : PairData) (w : Wit) (m : ℕ) (r : ℝ) : Quad ℝ :=
  qadd (at' r) (jO (at' r) w (3 * D.Dt ^ 3) (e1 D.Dt D.a D.b m) (e2 D.Dt D.a D.b m) (e3 D.a D.b m))
    (jO (at' r) w (3 * D.Dt ^ 3) (e1 D.Dt D.a D.b (m - 1)) (e2 D.Dt D.a D.b (m - 1)) (e3 D.a D.b (m - 1)))
    (4 - m) m ((at' r).of [])

theorem lossR_value (D : PairData) (w : Wit) (m : ℕ) (r s : ℝ) : qv (lossR D w m r) s =
    (4 - m) * jr w r s (3 * D.Dt ^ 3) (e1 D.Dt D.a D.b m) (e2 D.Dt D.a D.b m) (e3 D.a D.b m) +
    m * jr w r s (3 * D.Dt ^ 3) (e1 D.Dt D.a D.b (m - 1)) (e2 D.Dt D.a D.b (m - 1)) (e3 D.a D.b (m - 1)) := by
  have a := jO_value w (3 * D.Dt ^ 3) (e1 D.Dt D.a D.b m) (e2 D.Dt D.a D.b m) (e3 D.a D.b m) r s
  have b := jO_value w (3 * D.Dt ^ 3) (e1 D.Dt D.a D.b (m - 1)) (e2 D.Dt D.a D.b (m - 1)) (e3 D.a D.b (m - 1)) r s
  push_cast at a b
  rw [← a, ← b]
  simp only [lossR]
  generalize jO (at' r) w (3 * D.Dt ^ 3) (e1 D.Dt D.a D.b m) (e2 D.Dt D.a D.b m) (e3 D.a D.b m) = p
  generalize jO (at' r) w (3 * D.Dt ^ 3) (e1 D.Dt D.a D.b (m - 1)) (e2 D.Dt D.a D.b (m - 1)) (e3 D.a D.b (m - 1)) = q
  simp only [qv, qadd, at', ev_nil]
  push_cast
  ring

theorem lossR_sum (D : PairData) (hS : (D.S : ℝ) ≠ 0) (w : Wit) (r s t : ℝ) :
    ∑ m ∈ range 5, bw (xa D t) (xb D t) m * qv (lossR D w m r) s =
      -(32 * 4398046511104 * (3 * D.Dt ^ 3) * D.S * (D.b - D.a) ^ 4 * (r ^ 3 * (lossv D w (1 - t - (r ^ 2 + s ^ 2) / 2) / 2))) := by
  simp only [lossR_value]
  have J := jr_t D hS w r s t
  have L := jr_lin w r s
  generalize jr w r s = f at J L ⊢
  rw [L 1 t (t ^ 2) (t ^ 3)] at J
  generalize f 1 0 0 0 = f0, f 0 1 0 0 = f1, f 0 0 1 0 = f2, f 0 0 0 1 = f3 at J L
  have T := layers_sum D.Dt D.a D.b t f0 f1 f2 f3 f0 f1 f2 f3 0 0 0 0 0 0
  have x : (D.Dt : ℝ) * t - D.a = xa D t := rfl
  have y : (D.b : ℝ) - D.Dt * t = xb D t := rfl
  have B : xb D t + xa D t = D.b - D.a := by rw [xa, xb]; ring
  simp only [x, y] at T
  simp only [sum_range_succ, range_zero, sum_empty, zero_add]
  simp only [L (3 * (D.Dt : ℝ) ^ 3)]
  have T' := T.trans (c := 4 * ((D.b : ℝ) - D.a) ^ 4 * (3 * D.Dt ^ 3) * (f0 + t * f1 + t ^ 2 * f2 + t ^ 3 * f3)) (by
    linear_combination (4 * ((D.b : ℝ) - D.a) ^ 3 * (3 * D.Dt ^ 3) * (f0 + t * f1 + t ^ 2 * f2 + t ^ 3 * f3)) * B)
  refine Eq.trans ?_ (T'.trans ?_)
  · simp only [e1, e2, e3]
    push_cast
    ring
  · linear_combination (4 * ((D.b : ℝ) - D.a) ^ 4 * (3 * D.Dt ^ 3)) * J

/-- What the flags of a layer say. -/
theorem layer_sound {G : Grid} {D : PairData} {m : ℕ} (hX : G.X = 2 * G.H)
    (h : (layer G D m).a0.2 = true ∧ (layer G D m).a1.2 = true ∧ (layer G D m).a2.2 = true ∧ (layer G D m).a3.2 = true) :
    readsOk G D ∧ ∀ r, ev (layer G D m).a0.1 r = (layerR G D m r).a0 ∧ ev (layer G D m).a1.1 r = (layerR G D m r).a1 ∧
      ev (layer G D m).a2.1 r = (layerR G D m r).a2 ∧ ev (layer G D m).a3.1 r = (layerR G D m r).a3 := by
  simp only [layer, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨o0, o1, o2, o3, o4, o5, o6, o7⟩, q0⟩, q1, q2, q3⟩ := h
  refine ⟨⟨hX, ?_⟩, fun r => ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact o0
    · exact o1
    · exact o2
    · exact o3
    · exact o4
    · exact o5
    · exact o6
    · exact o7
  · have R : QRel G.X _ (layerR G D m) := qadd_rel (zO_rel G.X D.S (shiftPoly G PairRow.a0 rad0 D) (shiftPoly G PairRow.a1 rad1 D)
      (shiftPoly G PairRow.a2 rad2 D) (shiftPoly G PairRow.a3 rad3 D) D.cA (3 * D.Dt ^ 3)
      (e1 D.Dt D.a D.b m) (e2 D.Dt D.a D.b m) (e3 D.a D.b m))
      (zO_rel G.X D.S (shiftPoly G PairRow.b0 rad0 D) (shiftPoly G PairRow.b1 rad1 D)
      (shiftPoly G PairRow.b2 rad2 D) (shiftPoly G PairRow.b3 rad3 D) D.cB (3 * D.Dt ^ 3)
      (e1 D.Dt D.a D.b (m - 1)) (e2 D.Dt D.a D.b (m - 1)) (e3 D.a D.b (m - 1)))
      (4 - m) m (Rel.of' G.X [0, 0, 0, 16 * 4398046511104 * (3 * D.Dt ^ 3) * D.kap.getD m 0])
    exact ⟨read_sound hX R.h0 q0 r, read_sound hX R.h1 q1 r, read_sound hX R.h2 q2 r, read_sound hX R.h3 q3 r⟩

theorem lossLayer_sound {G : Grid} {D : PairData} {w : Wit} {m : ℕ} (hX : G.X = 2 * G.H)
    (h : (lossLayer G D w m).a0.2 = true ∧ (lossLayer G D w m).a1.2 = true ∧ (lossLayer G D w m).a2.2 = true ∧ (lossLayer G D w m).a3.2 = true) (r : ℝ) :
    ev (lossLayer G D w m).a0.1 r = (lossR D w m r).a0 ∧ ev (lossLayer G D w m).a1.1 r = (lossR D w m r).a1 ∧
      ev (lossLayer G D w m).a2.1 r = (lossR D w m r).a2 ∧ ev (lossLayer G D w m).a3.1 r = (lossR D w m r).a3 := by
  simp only [lossLayer] at h ⊢
  obtain ⟨q0, q1, q2, q3⟩ := h
  have R : QRel G.X _ (lossR D w m) := qadd_rel (jO_rel G.X w (3 * D.Dt ^ 3) (e1 D.Dt D.a D.b m) (e2 D.Dt D.a D.b m) (e3 D.a D.b m))
    (jO_rel G.X w (3 * D.Dt ^ 3) (e1 D.Dt D.a D.b (m - 1)) (e2 D.Dt D.a D.b (m - 1)) (e3 D.a D.b (m - 1)))
    (4 - m) m (Rel.of' G.X [])
  exact ⟨read_sound hX R.h0 q0 r, read_sound hX R.h1 q1 r, read_sound hX R.h2 q2 r, read_sound hX R.h3 q3 r⟩

theorem quad_table {H M d n q1 q2 K v e a1 : ℕ} {l1 : List ℕ} {a2 : ℕ} {l2 : List ℕ} {Q J : Quad (Poly × Bool)}
    (T : tableOk H M d n q1 q2 K v e a1 l1 a2 l2 (add Q.a0.1 J.a0.1) (add Q.a1.1 J.a1.1) (add Q.a2.1 J.a2.1) (add Q.a3.1 J.a3.1) = true)
    {A B : ℝ → Quad ℝ} (hv : ∀ r, ev Q.a0.1 r = (A r).a0 ∧ ev Q.a1.1 r = (A r).a1 ∧ ev Q.a2.1 r = (A r).a2 ∧ ev Q.a3.1 r = (A r).a3)
    (hu : ∀ r, ev J.a0.1 r = (B r).a0 ∧ ev J.a1.1 r = (B r).a1 ∧ ev J.a2.1 r = (B r).a2 ∧ ev J.a3.1 r = (B r).a3)
    {r s : ℝ} (r0 : (a1 : ℝ) ≤ d * r) (r1 : d * r < e) (s0 : (a2 : ℝ) ≤ d * s) (s1 : d * s < e) :
    0 ≤ s ^ 3 * (qv (A r) s + qv (B r) s) + r ^ 3 * (qv (A s) r + qv (B s) r) := by
  have t := tableOk_sound (A := ![add Q.a0.1 J.a0.1, add Q.a1.1 J.a1.1, add Q.a2.1 J.a2.1, add Q.a3.1 J.a3.1]) T r0 r1 s0 s1
  obtain ⟨v0, v1, v2, v3⟩ := hv r
  obtain ⟨V0, V1, V2, V3⟩ := hv s
  obtain ⟨u0, u1, u2, u3⟩ := hu r
  obtain ⟨U0, U1, U2, U3⟩ := hu s
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ev_add,
    v0, v1, v2, v3, V0, V1, V2, V3, u0, u1, u2, u3, U0, U1, U2, U3] at t
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] at t
  have e3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [e3] at t
  refine le_of_le_of_eq t ?_
  simp only [qv]
  ring

theorem pairWit_sound {G : Grid} {D : PairData} {w : Wit} {m : ℕ} (h : pairWit G D w m = true) :
    readsOk G (D.withKap w.kapW) ∧
    ∀ r s : ℝ, (G.a1 : ℝ) ≤ G.d * r → G.d * r < G.e → (G.a2 : ℝ) ≤ G.d * s → G.d * s < G.e →
    0 ≤ s ^ 3 * (qv (layerR G (D.withKap w.kapW) m r) s + qv (lossR D w m r) s) +
      r ^ 3 * (qv (layerR G (D.withKap w.kapW) m s) r + qv (lossR D w m s) r) := by
  simp only [pairWit, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hX, f, g, T⟩ := h
  obtain ⟨R, v⟩ := layer_sound hX f
  exact ⟨R, fun r s r0 r1 s0 s1 => quad_table T v (lossLayer_sound hX g) r0 r1 s0 s1⟩

/-- The inequality for a special point. -/
theorem wit_point {G : Grid} {D : PairData} {w : Wit} (h : ∀ m < 5, pairWit G D w m = true) (hD : D.rows.length = 15)
    (hS : 0 < D.S) (hT : 0 < D.Dt) (hL : D.a < D.b) {t : ℝ} (ta : 0 ≤ xa D t) (tb : 0 ≤ xb D t) {r s : ℝ}
    (r0 : 0 < r) (s0 : 0 < s) (r1 : (G.a1 : ℝ) ≤ G.d * r) (r2 : G.d * r < G.e) (s1 : (G.a2 : ℝ) ≤ G.d * s)
    (s2 : G.d * s < G.e) :
    lossv D w (1 - t - (r ^ 2 + s ^ 2) / 2) ≤
      freeTerm 15 (shv D t) (fcv D t) t (1 - r ^ 2 / 2) (1 - s ^ 2 / 2) r s + kpv (D.withKap w.kapW) t := by
  have R := (pairWit_sound (h 0 (by norm_num))).1
  have a := sum_nonneg fun m (hm : m ∈ range 5) =>
    mul_nonneg (bw_nonneg ta tb m) ((pairWit_sound (h m (mem_range.mp hm))).2 r s r1 r2 s1 s2)
  have S0 : (0 : ℝ) < D.S := Int.cast_pos.mpr hS
  have T0 : (0 : ℝ) < D.Dt := Int.cast_pos.mpr hT
  have L0 : (0 : ℝ) < D.b - D.a := by have : (D.a : ℝ) < D.b := Int.cast_lt.mpr hL; linarith
  set D' := D.withKap w.kapW with hD'
  have e : ∑ m ∈ range 5, bw (xa D t) (xb D t) m *
      (s ^ 3 * (qv (layerR G D' m r) s + qv (lossR D w m r) s) + r ^ 3 * (qv (layerR G D' m s) r + qv (lossR D w m s) r)) =
      s ^ 3 * (∑ m ∈ range 5, bw (xa D' t) (xb D' t) m * qv (layerR G D' m r) s + ∑ m ∈ range 5, bw (xa D t) (xb D t) m * qv (lossR D w m r) s) +
      r ^ 3 * (∑ m ∈ range 5, bw (xa D' t) (xb D' t) m * qv (layerR G D' m s) r + ∑ m ∈ range 5, bw (xa D t) (xb D t) m * qv (lossR D w m s) r) := by
    have x' : xa D' t = xa D t := rfl
    have y' : xb D' t = xb D t := rfl
    rw [x', y', ← sum_add_distrib, ← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun m _ => by ring
  rw [e, layers_half (D := D') R hD hS.ne' (sub_ne_zero.mpr hL.ne'), layers_half (D := D') R hD hS.ne' (sub_ne_zero.mpr hL.ne'),
    lossR_sum D S0.ne', lossR_sum D S0.ne', add_comm (s ^ 2) (r ^ 2)] at a
  have f1 : (D'.Dt : ℝ) = D.Dt := rfl
  have f2 : (D'.S : ℝ) = D.S := rfl
  have f3 : (D'.a : ℝ) = D.a := rfl
  have f4 : (D'.b : ℝ) = D.b := rfl
  have f5 : shv D' t = shv D t := rfl
  have f6 : fcv D' t = fcv D t := rfl
  rw [f1, f2, f3, f4] at a
  generalize lossv D w (1 - t - (r ^ 2 + s ^ 2) / 2) = J at a ⊢
  have f : s ^ 3 * (32 * 4398046511104 * (3 * D.Dt ^ 3) * D.S * (D.b - D.a) ^ 4 * half D' t r s +
        -(32 * 4398046511104 * (3 * D.Dt ^ 3) * D.S * (D.b - D.a) ^ 4 * (r ^ 3 * (J / 2)))) +
      r ^ 3 * (32 * 4398046511104 * (3 * D.Dt ^ 3) * D.S * (D.b - D.a) ^ 4 * half D' t s r +
        -(32 * 4398046511104 * (3 * D.Dt ^ 3) * D.S * (D.b - D.a) ^ 4 * (s ^ 3 * (J / 2)))) =
      (32 * 4398046511104 * (3 * D.Dt ^ 3) * D.S * (D.b - D.a) ^ 4 * (r ^ 3 * s ^ 3)) *
        (freeTerm 15 (shv D t) (fcv D t) t (1 - r ^ 2 / 2) (1 - s ^ 2 / 2) r s + kpv D' t - J) := by
    simp only [half, freeTerm, f5, f6]
    field_simp
    ring
  rw [f] at a
  linarith [nonneg_of_mul_nonneg_right a (by positivity)]

theorem witKap_sound {D : PairData} {w : Wit} (h : witKap D w 5 = true) (hS : 0 < D.S) (hL : D.a < D.b)
    {t : ℝ} (ta : 0 ≤ xa D t) (tb : 0 ≤ xb D t) :
    24 * kpv (D.withKap w.kap) t + 2 * kpv (D.withKap w.kapW) t ≤ 26 * kpv D t := by
  have S0 : (0 : ℝ) < D.S := Int.cast_pos.mpr hS
  have L0 : (0 : ℝ) < D.b - D.a := by have : (D.a : ℝ) < D.b := Int.cast_lt.mpr hL; linarith
  have k : ∀ m < 5, 24 * (w.kap.getD m 0 : ℝ) + 2 * w.kapW.getD m 0 ≤ 26 * D.kap.getD m 0 := by
    simp only [witKap, Bool.and_eq_true, decide_eq_true_eq] at h
    intro m hm
    interval_cases m <;> first | exact_mod_cast h.1 | exact_mod_cast h.2.1 | exact_mod_cast h.2.2.1 | exact_mod_cast h.2.2.2.1 | exact_mod_cast h.2.2.2.2.1
  have s := sum_le_sum fun m (hm : m ∈ range 5) => mul_le_mul_of_nonneg_left (k m (mem_range.mp hm)) (bw_nonneg ta tb m)
  have e1 : 26 * kpv D t = (∑ m ∈ range 5, bw (xa D t) (xb D t) m * (26 * D.kap.getD m 0)) / (D.S * (D.b - D.a) ^ 4) := by
    rw [kpv, ← mul_div_assoc, mul_sum]; congr 1; exact sum_congr rfl fun m _ => by ring
  have e2 : 24 * kpv (D.withKap w.kap) t + 2 * kpv (D.withKap w.kapW) t =
      (∑ m ∈ range 5, bw (xa D t) (xb D t) m * (24 * (w.kap.getD m 0 : ℝ) + 2 * w.kapW.getD m 0)) / (D.S * (D.b - D.a) ^ 4) := by
    have a : kpv (D.withKap w.kap) t = (∑ m ∈ range 5, bw (xa D t) (xb D t) m * (w.kap.getD m 0 : ℝ)) / (D.S * (D.b - D.a) ^ 4) := rfl
    have b : kpv (D.withKap w.kapW) t = (∑ m ∈ range 5, bw (xa D t) (xb D t) m * (w.kapW.getD m 0 : ℝ)) / (D.S * (D.b - D.a) ^ 4) := rfl
    rw [a, b, ← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_sum, mul_sum, ← sum_add_distrib]
    congr 1; exact sum_congr rfl fun m _ => by ring
  rw [e1, e2]
  exact div_le_div_of_nonneg_right s (by positivity)

/-- A pair of points of a minimizer cannot have two special points whose losses have a nonnegative sum. -/
theorem pair_witnesses {X H : ℤ} {n : ℕ} {D : PairData} {w : Wit} {G G' : Grid} {cuts : List ℤ}
    (hsc : pairScal X H n D cuts = true) (hf : ∀ m < 5, pairFree G (D.withKap w.kap) m = true) (he : 2 * G.d < G.e)
    (hw : ∀ m < 5, pairWit G' D w m = true) (he' : 2 * G'.d < G'.e) (hk : witKap D w 5 = true)
    {Y : Config} (hY : minimizes Y)
    (hp : ∀ i j, i ≠ j → hs 15 (pv D) ⟪Y i, Y j⟫ ≤ ‖Y i - Y j‖⁻¹) {i j : Label} (hij : i ≠ j)
    (h0 : -1 < ⟪Y i, Y j⟫) (ha : (D.a : ℝ) ≤ D.Dt * ⟪Y i, Y j⟫) (hb : D.Dt * ⟪Y i, Y j⟫ ≤ D.b)
    (hz : ∀ a b, a ≠ b → (G.a1 : ℝ) ≤ G.d * ‖Y a - Y b‖ ∧ (G.a2 : ℝ) ≤ G.d * ‖Y a - Y b‖ ∧
      (G'.a1 : ℝ) ≤ G'.d * ‖Y a - Y b‖ ∧ (G'.a2 : ℝ) ≤ G'.d * ‖Y a - Y b‖)
    {z z' : Label} (zz : z ≠ z') (zi : z ≠ i) (zj : z ≠ j) (zi' : z' ≠ i) (zj' : z' ≠ j)
    (loss : 0 ≤ lossv D w (1 - ⟪Y i, Y j⟫ - (‖Y i - Y z‖ ^ 2 + ‖Y j - Y z‖ ^ 2) / 2) +
      lossv D w (1 - ⟪Y i, Y j⟫ - (‖Y i - Y z'‖ ^ 2 + ‖Y j - Y z'‖ ^ 2) / 2)) : U < energy Y := by
  obtain ⟨hS, hR, hT, hL, hm, hE, hD, hρ, hq⟩ := pairScal_sound hsc
  have hy := hY.1.2
  have d0 : 0 < ‖Y i - Y j‖ := chord_pos hY.1 hij
  have te : ⟪Y i, Y j⟫ = 1 - ‖Y i - Y j‖ ^ 2 / 2 := inner_eq_chord hy i j
  have t1 : ⟪Y i, Y j⟫ < 1 := by rw [te]; nlinarith [sq_pos_of_pos d0]
  have hc : Real.cos (Real.arccos ⟪Y i, Y j⟫) = ⟪Y i, Y j⟫ := Real.cos_arccos h0.le t1.le
  have hs0 : 0 < Real.sin (Real.arccos ⟪Y i, Y j⟫) :=
    Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr t1) (Real.arccos_lt_pi.mpr h0)
  have ta : 0 ≤ xa D ⟪Y i, Y j⟫ := by rw [xa]; linarith
  have tb : 0 ≤ xb D ⟪Y i, Y j⟫ := by rw [xb]; linarith
  obtain ⟨c0, q⟩ := hq _ _ ta tb hc
  have T := two_marks hY hij 15 (by norm_num) (pv D) hp (shv D ⟪Y i, Y j⟫) (rhv D)
    (fun l hl => ⟨(hρ l hl).1, (hρ l hl).2.imp id fun a => a _⟩) (fcv D ⟪Y i, Y j⟫) h0 hc hs0
  have m0 : (0 : ℝ) < D.mu / D.E := div_pos (Int.cast_pos.mpr hm) (Int.cast_pos.mpr hE)
  have tan := tangent_inv d0 m0
  rw [← te] at tan
  have co : 0 ≤ 1 + fcv D ⟪Y i, Y j⟫ * (1 + ⟪Y i, Y j⟫) := by nlinarith
  have tan := mul_le_mul_of_nonneg_left tan co
  have up : ∀ a b, (G.d : ℝ) * ‖Y a - Y b‖ < G.e ∧ (G'.d : ℝ) * ‖Y a - Y b‖ < G'.e := by
    intro a b
    have l := chord_le hy a b
    have k : (2 * G.d : ℝ) < G.e := by exact_mod_cast he
    have k' : (2 * G'.d : ℝ) < G'.e := by exact_mod_cast he'
    exact ⟨by linarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) G.d)],
      by linarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) G'.d)]⟩
  set t := ⟪Y i, Y j⟫ with ht
  set f : Label → ℝ := fun z => freeTerm 15 (shv D t) (fcv D t) t ⟪Y i, Y z⟫ ⟪Y j, Y z⟫ ‖Y i - Y z‖ ‖Y j - Y z‖ with hfz
  have K := witKap_sound hk hS hL ta tb
  have F : ∀ z, z ≠ i → z ≠ j → -kpv (D.withKap w.kap) t ≤ f z := by
    intro z zi zj
    have a := hz i z zi.symm
    have b := hz j z zj.symm
    have := free_point (D := D.withKap w.kap) hf hD hS hT hL ta tb (chord_pos hY.1 zi.symm) (chord_pos hY.1 zj.symm)
      a.1 (up i z).1 b.2.1 (up j z).1
    rw [← inner_eq_chord hy i z, ← inner_eq_chord hy j z] at this
    have e : freeTerm 15 (shv (D.withKap w.kap) t) (fcv (D.withKap w.kap) t) t ⟪Y i, Y z⟫ ⟪Y j, Y z⟫ ‖Y i - Y z‖ ‖Y j - Y z‖ = f z := rfl
    linarith
  have W : ∀ z, z ≠ i → z ≠ j → lossv D w (1 - t - (‖Y i - Y z‖ ^ 2 + ‖Y j - Y z‖ ^ 2) / 2) - kpv (D.withKap w.kapW) t ≤ f z := by
    intro z zi zj
    have a := hz i z zi.symm
    have b := hz j z zj.symm
    have := wit_point hw hD hS hT hL ta tb (chord_pos hY.1 zi.symm) (chord_pos hY.1 zj.symm)
      a.2.2.1 (up i z).2 b.2.2.2 (up j z).2
    rw [← inner_eq_chord hy i z, ← inner_eq_chord hy j z] at this
    linarith
  have zm : z ∈ ({i, j} : Finset Label)ᶜ := by simp [zi, zj]
  have zm' : z' ∈ (({i, j} : Finset Label)ᶜ).erase z := by simp [zi', zj', zz.symm]
  have S1 := add_sum_erase _ f zm
  have S2 := add_sum_erase _ f zm'
  have S3 : ∑ x ∈ ((({i, j} : Finset Label)ᶜ).erase z).erase z', -kpv (D.withKap w.kap) t ≤
      ∑ x ∈ ((({i, j} : Finset Label)ᶜ).erase z).erase z', f x := sum_le_sum fun x hx => by
    have : x ≠ i ∧ x ≠ j := by
      have := mem_of_mem_erase (mem_of_mem_erase hx)
      simpa using this
    exact F x this.1 this.2
  have card : ((((({i, j} : Finset Label)ᶜ).erase z).erase z')).card = 24 := by
    rw [card_erase_of_mem zm', card_erase_of_mem zm, others_card hij]
  rw [sum_const, card, nsmul_eq_mul] at S3
  push_cast at S3
  have W1 := W z zi zj
  have W2 := W z' zi' zj'
  have T' := T
  linarith

end T28.Two
