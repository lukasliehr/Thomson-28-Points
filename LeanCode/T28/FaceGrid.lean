import T28.FaceCredit

/-! # From the tests of the node tables to the angles on all cells -/
noncomputable section
namespace T28.Face
open Real CaseGeometry K

theorem allL_get {α : Type} {f : ℕ → α → Bool} {l : List α} {s : ℕ} (h : allL f s l = true) {j : ℕ} (hj : j < l.length) (d : α) :
    f (s + j) (l.getD j d) = true := by
  induction l generalizing s j with
  | nil => simp at hj
  | cons a l ih =>
    simp only [allL, Bool.and_eq_true] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have := ih h.2 (j := j) (by simpa using hj)
      rw [Nat.succ_add] at this
      simpa [Nat.add_assoc, Nat.add_comm 1 j, Nat.succ_eq_add_one] using this

def nd (L : List Nd) (i : ℕ) : Nd := L.getD i ⟨0, 0, 0, 0, 0⟩
def pt (L : List Nd) (i : ℕ) : ℝ := (nd L i).x / 16384
def wd (L : List Nd) (i : ℕ) : ℝ := pt L (i+1) - pt L i

structure Axis (L : List Nd) : Prop where
  nice : ∀ i < L.length, (nd L i).l ≤ (nd L i).x ∧ (nd L i).x ≤ (nd L i).h ∧ (nd L i).h < 16384
  step : ∀ i, i + 1 < L.length → (nd L i).h = (nd L (i+1)).x ∧ (nd L (i+1)).l = (nd L i).x ∧ (nd L i).x < (nd L (i+1)).x ∧
    (nd L (i+1)).x - (nd L i).x ≤ (nd L i).w ∧ (nd L (i+1)).x - (nd L i).x ≤ (nd L (i+1)).w

theorem axis_of {L : List Nd} (h : axisOK L = true) : Axis L := by
  induction L with
  | nil => exact ⟨fun i h => absurd h (by simp), fun i h => absurd h (by simp)⟩
  | cons a l ih =>
    rw [axisOK.eq_def] at h
    dsimp only at h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have I := ih h3
    simp only [Bool.and_eq_true] at h1
    have n0 : a.l ≤ a.x ∧ a.x ≤ a.h ∧ a.h < 16384 :=
      ⟨Nat.le_of_ble_eq_true h1.2.1, Nat.le_of_ble_eq_true h1.2.2.1, Nat.lt_succ_of_le (Nat.le_of_ble_eq_true h1.2.2.2)⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · cases i with
      | zero => simpa [nd] using n0
      | succ i => simpa [nd] using I.nice i (by simpa using hi)
    · cases i with
      | succ i => simpa [nd] using I.step i (by simpa using hi)
      | zero =>
        cases l with
        | nil => simp at hi
        | cons b l =>
          simp only [Bool.and_eq_true] at h2
          obtain ⟨e1, e2, e3, e4, e5⟩ := h2
          have e1 := Nat.eq_of_beq_eq_true e1
          have e2 := Nat.eq_of_beq_eq_true e2
          have e3 := Nat.le_of_ble_eq_true e3
          have e4 := Nat.le_of_ble_eq_true e4
          have e5 := Nat.le_of_ble_eq_true e5
          simp only [nd, List.getD_cons_zero, List.getD_cons_succ, zero_add]
          exact ⟨e1, e2, e3, e4, e5⟩

def iv (L : List Nd) (i : ℕ) : Iv := ⟨(nd L i).x, (nd L (i+1)).x, mx (nd L i).e (nd L (i+1)).e⟩
theorem ivs_get {L : List Nd} {i : ℕ} (h : i + 1 < L.length) : i < (ivs L).length ∧ (ivs L).getD i ⟨0, 0, 0⟩ = iv L i := by
  induction L generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases l with
    | nil => simp at h
    | cons b l =>
      cases i with
      | zero => simp [ivs, iv, nd]
      | succ i =>
        have := ih (i := i) (by simpa using h)
        simp only [ivs, List.length_cons, List.getD_cons_succ] at this ⊢
        exact ⟨by omega, by rw [this.2]; simp [iv, nd]⟩

section cells
variable {L : List Nd} (A : Axis L) {i : ℕ} (hi : i + 1 < L.length)
include A hi
theorem pt_lt : pt L i < pt L (i+1) := by
  have : ((nd L i).x : ℝ) < (nd L (i+1)).x := by exact_mod_cast (A.step i hi).2.2.1
  exact div_lt_div_of_pos_right this (by norm_num)
omit A hi in
theorem Ic_iv : Ic (iv L i) = Set.Icc (pt L i) (pt L (i+1)) := rfl
/-- The cell lies in the double cell of each of its corners. -/
theorem cell_sub {a : ℕ} (ha : a = i ∨ a = i + 1) : (nd L a).l / 16384 ≤ pt L i ∧ pt L (i+1) ≤ (nd L a).h / 16384 := by
  have s := A.step i hi
  rcases ha with rfl | rfl
  · have := (A.nice a (by omega)).1
    exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast this) (by norm_num), by rw [s.1]; rfl⟩
  · have := (A.nice (i+1) hi).2.1
    exact ⟨by rw [s.2.1]; rfl, div_le_div_of_nonneg_right (by exact_mod_cast this) (by norm_num)⟩
theorem cell_mem {a : ℕ} (ha : a = i ∨ a = i + 1) {t : ℝ} (ht : t ∈ Set.Icc (pt L i) (pt L (i+1))) : t ∈ Dc (nd L a) :=
  have s := cell_sub A hi ha
  ⟨s.1.trans ht.1, ht.2.trans s.2⟩
theorem cell_wd {a : ℕ} (ha : a = i ∨ a = i + 1) : (pt L (i+1) - pt L i) ^ 2 / 8 ≤ ((nd L a).w / 16384 : ℝ) ^ 2 / 8 := by
  have s := A.step i hi
  have w : (nd L (i+1)).x - (nd L i).x ≤ (nd L a).w := by rcases ha with rfl | rfl; exacts [s.2.2.2.1, s.2.2.2.2]
  have w' : (((nd L (i+1)).x - (nd L i).x : ℕ) : ℝ) ≤ (nd L a).w := by exact_mod_cast w
  rw [Nat.cast_sub s.2.2.1.le] at w'
  have p := pt_lt A hi
  have : pt L (i+1) - pt L i ≤ (nd L a).w / 16384 := by
    unfold pt; rw [← sub_div]; exact div_le_div_of_nonneg_right w' (by norm_num)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) this 2) (by norm_num)
end cells

/-- A lowered node value: constants for the three directions on the double cell. -/
def Low (f : ℝ → ℝ → ℝ → ℝ) (a b c : Nd) (v : ℝ) : Prop := ∃ A B C : ℝ, (0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C) ∧
  (∀ y ∈ Dc b, ∀ z ∈ Dc c, Pays (fun x => f x y z) a A) ∧ (∀ x ∈ Dc a, ∀ z ∈ Dc c, Pays (fun y => f x y z) b B) ∧
  (∀ x ∈ Dc a, ∀ y ∈ Dc b, Pays (fun z => f x y z) c C) ∧
  v ≤ f (a.x / 16384) (b.x / 16384) (c.x / 16384) - A * ((a.w / 16384 : ℝ) ^ 2 / 8) - B * ((b.w / 16384 : ℝ) ^ 2 / 8)
    - C * ((c.w / 16384 : ℝ) ^ 2 / 8)

theorem Low.swap {f : ℝ → ℝ → ℝ → ℝ} {a b c : Nd} {v : ℝ} (h : Low f a b c v) : Low (fun y x z => f x y z) b a c v := by
  obtain ⟨A, B, C, h0, h1, h2, h3, h4⟩ := h
  exact ⟨B, A, C, ⟨h0.2.1, h0.1, h0.2.2⟩, h2, h1, fun x hx y hy => h3 y hy x hx, by linarith⟩
theorem Low.rot {f : ℝ → ℝ → ℝ → ℝ} {a b c : Nd} {v : ℝ} (h : Low f c a b v) : Low (fun x y z => f z x y) a b c v := by
  obtain ⟨A, B, C, h0, h1, h2, h3, h4⟩ := h
  exact ⟨B, C, A, ⟨h0.2.1, h0.2.2, h0.1⟩, fun y hy z hz => h2 z hz y hy, fun x hx z hz => h3 z hz x hx, h1, by linarith⟩

theorem Low.cell {f : ℝ → ℝ → ℝ → ℝ} {L1 L2 L3 : List Nd} (A1 : Axis L1) (A2 : Axis L2) (A3 : Axis L3) {i j k : ℕ}
    (hi : i + 1 < L1.length) (hj : j + 1 < L2.length) (hk : k + 1 < L3.length) {v : ℕ → ℕ → ℕ → ℝ}
    (h : Corners i j k fun a b c => Low f (nd L1 a) (nd L2 b) (nd L3 c) (v a b c)) {x y z : ℝ}
    (hx : x ∈ Set.Icc (pt L1 i) (pt L1 (i+1))) (hy : y ∈ Set.Icc (pt L2 j) (pt L2 (j+1)))
    (hz : z ∈ Set.Icc (pt L3 k) (pt L3 (k+1))) :
    lerp3 (pos (pt L1 i) (pt L1 (i+1)) x) (pos (pt L2 j) (pt L2 (j+1)) y) (pos (pt L3 k) (pt L3 (k+1)) z) v i j k ≤ f x y z := by
  classical
  let P (a b c : ℕ) (t : ℝ × ℝ × ℝ) : Prop := (0 ≤ t.1 ∧ 0 ≤ t.2.1 ∧ 0 ≤ t.2.2) ∧
    (∀ y ∈ Dc (nd L2 b), ∀ z ∈ Dc (nd L3 c), Pays (fun x => f x y z) (nd L1 a) t.1) ∧
    (∀ x ∈ Dc (nd L1 a), ∀ z ∈ Dc (nd L3 c), Pays (fun y => f x y z) (nd L2 b) t.2.1) ∧
    (∀ x ∈ Dc (nd L1 a), ∀ y ∈ Dc (nd L2 b), Pays (fun z => f x y z) (nd L3 c) t.2.2) ∧
    v a b c ≤ f (pt L1 a) (pt L2 b) (pt L3 c) - t.1 * (((nd L1 a).w / 16384 : ℝ) ^ 2 / 8)
      - t.2.1 * (((nd L2 b).w / 16384 : ℝ) ^ 2 / 8) - t.2.2 * (((nd L3 c).w / 16384 : ℝ) ^ 2 / 8)
  have ex : ∀ a b c, ∃ t : ℝ × ℝ × ℝ, (a = i ∨ a = i + 1) → (b = j ∨ b = j + 1) → (c = k ∨ c = k + 1) → P a b c t := by
    intro a b c
    by_cases ha : a = i ∨ a = i + 1
    · by_cases hb : b = j ∨ b = j + 1
      · by_cases hc : c = k ∨ c = k + 1
        · obtain ⟨A, B, C, h⟩ := h a b c ha hb hc
          exact ⟨(A, B, C), fun _ _ _ => h⟩
        · exact ⟨0, fun _ _ h => absurd h hc⟩
      · exact ⟨0, fun _ h => absurd h hb⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose t ht using ex
  refine lowered3 (f := f) (A := fun a b c => (t a b c).1) (B := fun a b c => (t a b c).2.1) (C := fun a b c => (t a b c).2.2)
    hx hy hz (pt_lt A1 hi) (pt_lt A2 hj) (pt_lt A3 hk)
    (fun a b c ha hb hc y hy z hz => (ht a b c ha hb hc).2.1 y (cell_mem A2 hj hb hy) z (cell_mem A3 hk hc hz) _ _ (pt_lt A1 hi)
      (cell_sub A1 hi ha).1 (cell_sub A1 hi ha).2)
    (fun a b c ha hb hc x hx z hz => (ht a b c ha hb hc).2.2.1 x (cell_mem A1 hi ha hx) z (cell_mem A3 hk hc hz) _ _ (pt_lt A2 hj)
      (cell_sub A2 hj hb).1 (cell_sub A2 hj hb).2)
    (fun a b c ha hb hc x hx y hy => (ht a b c ha hb hc).2.2.2.1 x (cell_mem A1 hi ha hx) y (cell_mem A2 hj hb hy) _ _ (pt_lt A3 hk)
      (cell_sub A3 hk hc).1 (cell_sub A3 hk hc).2)
    (fun a b c ha hb hc => (ht a b c ha hb hc).1) fun a b c ha hb hc => ?_
  obtain ⟨⟨p1, p2, p3⟩, -, -, -, e⟩ := ht a b c ha hb hc
  have q1 := mul_le_mul_of_nonneg_left (cell_wd A1 hi ha) p1
  have q2 := mul_le_mul_of_nonneg_left (cell_wd A2 hj hb) p2
  have q3 := mul_le_mul_of_nonneg_left (cell_wd A3 hk hc) p3
  linarith

/-- One angle at one node. -/
theorem one_sound {z x y : Nd} {d V : ℕ} (hd : 1 ≤ d) (nz : z.l ≤ z.x ∧ z.x ≤ z.h ∧ z.h < 16384)
    (nx : x.l ≤ x.x ∧ x.x ≤ x.h ∧ x.h < 16384) (ny : y.l ≤ y.x ∧ y.x ≤ y.h ∧ y.h < 16384)
    (hD : ∀ a ∈ Dc z, ∀ b ∈ Dc x, ∀ c ∈ Dc y, ((d : ℝ) / 16384 ^ 2) ^ 2 ≤ Δ a b c)
    (h : angOK z.x x.x y.x (top z x y d (d * (d * d)) V) = true) : Low (fun a b c => angle a b c) z x y (V / 2 ^ 30) := by
  obtain ⟨A, a0, a1, a2⟩ := own_sound hd nx.2.2 ny.2.2 hD
  obtain ⟨B, b0, b1, b2⟩ := off_sound hd nz.2.2 nx.2.2 ny.2.2 hD
  obtain ⟨C, c0, c1, c2⟩ := off_sound (z := z) (x := y) (y := x) hd nz.2.2 ny.2.2 nx.2.2
    (fun a ha b hb c hc => by have := hD a ha c hc b hb; rwa [Δ_swap] at this)
  have v := ang_sound (by omega) (by omega) h
  refine ⟨A, B, C, ⟨a0, b0, c0⟩, a2, b2, fun a ha b hb => ?_, ?_⟩
  · have := c2 a ha b hb
    simp only [angle_swap] at this; exact this
  · simp only [top, Nat.add_eq] at v
    generalize own z x y (d * (d * d)) = o1 at *
    generalize off z x y d (d * (d * d)) = o2 at *
    generalize off z y x d (d * (d * d)) = o3 at *
    push_cast at v
    rw [add_div, add_div, add_div] at v
    linarith

/-- What the test of a node proves. -/
theorem node_sound {a b c : Nd} {d V1 V2 V3 A : ℕ} (na : a.l ≤ a.x ∧ a.x ≤ a.h ∧ a.h < 16384)
    (nb : b.l ≤ b.x ∧ b.x ≤ b.h ∧ b.h < 16384) (nc : c.l ≤ c.x ∧ c.x ≤ c.h ∧ c.h < 16384)
    (h : nodeOK a b c d V1 V2 V3 A = true) :
    (∀ x ∈ Dc a, ∀ y ∈ Dc b, ∀ z ∈ Dc c, 0 < Δ x y z) ∧
    Low (fun x y z => angle x y z) a b c (V1 / 2 ^ 30) ∧ Low (fun x y z => angle y x z) a b c (V2 / 2 ^ 30) ∧
    Low (fun x y z => angle z x y) a b c (V3 / 2 ^ 30) ∧
    (A : ℝ) / 2 ^ 30 ≤ asum (a.x / 16384) (b.x / 16384) (c.x / 16384) + (a.e + b.e + c.e) / 2 ^ 30 := by
  simp only [nodeOK, Bool.and_eq_true, Nat.mul_eq] at h
  obtain ⟨hd, hD, t1, t2, t3, hA⟩ := h
  have hd := Nat.le_of_ble_eq_true hd
  have D := fun x hx y hy z hz => dlow_sound (a := a) (b := b) (c := c) hd nb.2.2 nc.2.2 (Nat.le_of_ble_eq_true hD) (z := x) hx (x := y) hy (y := z) hz
  have dp : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨fun x hx y hy z hz => lt_of_lt_of_le (by positivity) (D x hx y hy z hz), one_sound hd na nb nc D t1,
    (one_sound hd nb na nc (fun x hx y hy z hz => ?_) t2).swap, (one_sound hd nc na nb (fun x hx y hy z hz => ?_) t3).rot, ?_⟩
  · have := D y hy x hx z hz
    have s : Δ y x z = Δ x y z := by unfold Δ; ring
    rwa [s] at this
  · have := D y hy z hz x hx
    have s : Δ y z x = Δ x y z := by unfold Δ; ring
    rwa [s] at this
  · have v1 := ang_sound (by omega) (by omega) t1
    have v2 := ang_sound (by omega) (by omega) t2
    have v3 := ang_sound (by omega) (by omega) t3
    generalize top a b c d (d * (d * d)) V1 = T1 at *
    generalize top b a c d (d * (d * d)) V2 = T2 at *
    generalize top c a b d (d * (d * d)) V3 = T3 at *
    have hA : (A : ℝ) ≤ T1 + (T2 + T3) + (a.e + (b.e + c.e)) := by exact_mod_cast Nat.le_of_ble_eq_true hA
    have := div_le_div_of_nonneg_right hA (by positivity : (0 : ℝ) ≤ 2 ^ 30)
    refine this.trans ?_
    unfold asum
    have e : ((T1 : ℝ) + (T2 + T3) + (a.e + (b.e + c.e))) / 2 ^ 30 = T1 / 2 ^ 30 + T2 / 2 ^ 30 + T3 / 2 ^ 30 + (a.e + b.e + c.e) / 2 ^ 30 := by ring
    rw [e]; linarith
end T28.Face
#print axioms T28.Face.node_sound
#print axioms T28.Face.Low.cell
#print axioms T28.Face.ivs_get
