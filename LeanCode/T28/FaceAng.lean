import T28.FaceSide
import T28.FaceAxis

/-! # The angles on a whole grid, from the checks of the node tables -/
noncomputable section
namespace T28.Face
open Real CaseGeometry K

/-- The nodes that are used: the squares of the short sides near the node can have a sum above the bound for the long side. -/
def LvM (a b c : ℕ) : Prop := thrM.getD a 0 < (16384 - (nd axS b).l) + (16384 - (nd axS c).l)
theorem not_dead {x y T : ℕ} (h : T < (16384 - x) + (16384 - y)) : dead x y T = false := by
  have : ¬ dead x y T = true := fun e => absurd (Nat.le_of_ble_eq_true e) (not_le.mpr h)
  simpa using this
/-- The cells whose corners are used have tests for the credits. -/
theorem live_iv {i j k : ℕ} (hj : j + 1 < axS.length) (hk : k + 1 < axS.length) (A : Axis axS) (h : Corners i j k LvM) :
    dead (iv axS j).a (iv axS k).a (thrM.getD i 0) = false := by
  have := h i (j+1) (k+1) (.inl rfl) (.inr rfl) (.inr rfl)
  unfold LvM at this
  rw [(A.step j hj).2.1, (A.step k hk).2.1] at this
  exact not_dead this
theorem live_iv' {i j k : ℕ} (hj : j + 1 < axS.length) (hk : k + 1 < axS.length) (A : Axis axS) (h : Corners i j k LvM) :
    dead (iv axS k).a (iv axS j).a (thrM.getD i 0) = false := by
  have := h i (j+1) (k+1) (.inl rfl) (.inr rfl) (.inr rfl)
  unfold LvM at this
  rw [(A.step j hj).2.1, (A.step k hk).2.1, add_comm] at this
  exact not_dead this
theorem dead_zero {L2 L3 : List Nd} (A2 : Axis L2) (A3 : Axis L3) {j k : ℕ} (hj : j < L2.length) (hk : k < L3.length) :
    dead (nd L2 j).l (nd L3 k).l 0 = false := by
  have := A2.nice j hj
  have := A3.nice k hk
  exact not_dead (by omega)

/-- The grid of the nodes in `P`. -/
structure AngGrid (L1 L2 L3 : List Nd) (P : ℕ → ℕ → ℕ → Prop) (T1 T2 T3 A : ℕ → ℕ → ℕ → ℕ) : Prop where
  ax1 : Axis L1
  ax2 : Axis L2
  ax3 : Axis L3
  node : ∀ i < L1.length, ∀ j < L2.length, ∀ k < L3.length, P i j k →
    ∃ d, nodeOK (nd L1 i) (nd L2 j) (nd L3 k) d (T1 i j k) (T2 i j k) (T3 i j k) (A i j k) = true
  cred1 : ∀ i j k, i + 1 < L1.length → j + 1 < L2.length → k + 1 < L3.length → Corners i j k P →
    ∃ e d, credOK (iv L1 i) (iv L2 j) (iv L3 k) e d = true
  cred2 : ∀ i j k, i + 1 < L1.length → j + 1 < L2.length → k + 1 < L3.length → Corners i j k P →
    ∃ e d, credOK (iv L2 j) (iv L1 i) (iv L3 k) e d = true
  cred3 : ∀ i j k, i + 1 < L1.length → j + 1 < L2.length → k + 1 < L3.length → Corners i j k P →
    ∃ e d, credOK (iv L3 k) (iv L1 i) (iv L2 j) e d = true

theorem slab_node {q n : ℕ} {a : Nd} {L2 L3 : List Nd} {D T1 T2 T3 A : ℕ} (h : slabOK q n a L2 L3 D T1 T2 T3 A = true)
    {j k : ℕ} (hj : j < L2.length) (hk : k < L3.length) (hq : dead (nd L2 j).l (nd L3 k).l q = false) :
    nodeOK a (nd L2 j) (nd L3 k) (lane D (n * j + k)) (lane T1 (n * j + k)) (lane T2 (n * j + k)) (lane T3 (n * j + k))
      (lane A (n * j + k)) = true := by
  have h1 := allL_get h hj ⟨0, 0, 0, 0, 0⟩
  have h2 := allL_get h1 hk ⟨0, 0, 0, 0, 0⟩
  simp only [zero_add] at h2
  have h3 : (nodeOK a (nd L2 j) (nd L3 k) (lane D (n * j + k)) (lane T1 (n * j + k))
    (lane T2 (n * j + k)) (lane T3 (n * j + k)) (lane A (n * j + k)) || dead (nd L2 j).l (nd L3 k).l q) = true := h2
  rwa [hq, Bool.or_false] at h3

theorem cred_node {dd : ℕ → Iv → Iv → Bool} {n : ℕ} {z : Iv} {L2 L3 : List Nd} {T : ℕ} (h : creditOK dd n z (ivs L2) (ivs L3) T = true)
    {j k : ℕ} (hj : j + 1 < L2.length) (hk : k + 1 < L3.length) (hq : dd j (iv L2 j) (iv L3 k) = false) :
    ∃ e d, credOK z (iv L2 j) (iv L3 k) e d = true := by
  have h1 := allL_get h (ivs_get hj).1 ⟨0, 0, 0⟩
  have h2 := allL_get h1 (ivs_get hk).1 ⟨0, 0, 0⟩
  rw [(ivs_get hj).2, (ivs_get hk).2] at h2
  simp only [zero_add] at h2
  refine ⟨Nat.mod (lane T (n * j + k)) 4294967296, (lane T (n * j + k)) >>> 32, ?_⟩
  have h3 : (credOK z (iv L2 j) (iv L3 k) (Nat.mod (lane T (n * j + k)) 4294967296)
    ((lane T (n * j + k)) >>> 32) || dd j (iv L2 j) (iv L3 k)) = true := h2
  rwa [hq, Bool.or_false] at h3

/-- Credit of a node, in the unit 1. -/
def cr (L : List Nd) (i : ℕ) : ℝ := (nd L i).e / 2 ^ 30
theorem cr_le (L : List Nd) (i : ℕ) : cr L i ≤ (iv L i).e / 2 ^ 30 ∧ cr L (i+1) ≤ (iv L i).e / 2 ^ 30 := by
  have e : ((iv L i).e : ℝ) = max ((nd L i).e : ℝ) ((nd L (i+1)).e) := by
    show ((mx _ _ : ℕ) : ℝ) = _; rw [mx_eq, Nat.cast_max]
  rw [e]
  exact ⟨div_le_div_of_nonneg_right (le_max_left ..) (by positivity), div_le_div_of_nonneg_right (le_max_right ..) (by positivity)⟩

variable {L1 L2 L3 : List Nd} {P : ℕ → ℕ → ℕ → Prop} {T1 T2 T3 A : ℕ → ℕ → ℕ → ℕ}

theorem Tri.of_low {f : ℝ → ℝ → ℝ → ℝ} (A1 : Axis L1) (A2 : Axis L2) (A3 : Axis L3) {i j k : ℕ}
    (hi : i + 1 < L1.length) (hj : j + 1 < L2.length) (hk : k + 1 < L3.length) {v : ℕ → ℕ → ℕ → ℝ}
    (h : Corners i j k fun a b c => Low f (nd L1 a) (nd L2 b) (nd L3 c) (v a b c)) : Tri L1 L2 L3 i j k f v 0 0 0 :=
  fun x hx y hy z hz => by have := Low.cell A1 A2 A3 hi hj hk h hx hy hz; linarith

/-- The angles on a cell whose corners are used. -/
theorem AngGrid.cell (G : AngGrid L1 L2 L3 P T1 T2 T3 A) {i j k : ℕ} (hi : i + 1 < L1.length) (hj : j + 1 < L2.length)
    (hk : k + 1 < L3.length) (hq : Corners i j k P) :
    (∀ x ∈ Set.Icc (pt L1 i) (pt L1 (i+1)), ∀ y ∈ Set.Icc (pt L2 j) (pt L2 (j+1)), ∀ z ∈ Set.Icc (pt L3 k) (pt L3 (k+1)), 0 < Δ x y z) ∧
    Tri L1 L2 L3 i j k (fun x y z => angle x y z) (fun a b c => (T1 a b c : ℝ) / 2 ^ 30) 0 0 0 ∧
    Tri L1 L2 L3 i j k (fun x y z => angle y x z) (fun a b c => (T2 a b c : ℝ) / 2 ^ 30) 0 0 0 ∧
    Tri L1 L2 L3 i j k (fun x y z => angle z x y) (fun a b c => (T3 a b c : ℝ) / 2 ^ 30) 0 0 0 ∧
    ∃ ν1 ν2 ν3 : ℝ, ((iv L1 i).e : ℝ) / 2 ^ 30 ≤ ν1 * ((pt L1 (i+1) - pt L1 i) ^ 2 / 8) ∧
      ((iv L2 j).e : ℝ) / 2 ^ 30 ≤ ν2 * ((pt L2 (j+1) - pt L2 j) ^ 2 / 8) ∧
      ((iv L3 k).e : ℝ) / 2 ^ 30 ≤ ν3 * ((pt L3 (k+1) - pt L3 k) ^ 2 / 8) ∧
      Tri L1 L2 L3 i j k (fun x y z => asum x y z) (fun a b c => (A a b c : ℝ) / 2 ^ 30 - (cr L1 a + cr L2 b + cr L3 c)) (-ν1) (-ν2) (-ν3) := by
  have N : Corners i j k fun a b c => _ := fun a b c ha hb hc => by
    have l1 : a < L1.length := by omega
    have l2 : b < L2.length := by omega
    have l3 : c < L3.length := by omega
    obtain ⟨d, h⟩ := G.node a l1 b l2 c l3 (hq a b c ha hb hc)
    exact node_sound (G.ax1.nice a l1) (G.ax2.nice b l2) (G.ax3.nice c l3) h
  have D : ∀ x ∈ Set.Icc (pt L1 i) (pt L1 (i+1)), ∀ y ∈ Set.Icc (pt L2 j) (pt L2 (j+1)), ∀ z ∈ Set.Icc (pt L3 k) (pt L3 (k+1)),
      0 < Δ x y z := fun x hx y hy z hz =>
    (N i j k (.inl rfl) (.inl rfl) (.inl rfl)).1 x (cell_mem G.ax1 hi (.inl rfl) hx) y (cell_mem G.ax2 hj (.inl rfl) hy)
      z (cell_mem G.ax3 hk (.inl rfl) hz)
  refine ⟨D, Tri.of_low G.ax1 G.ax2 G.ax3 hi hj hk fun a b c ha hb hc => (N a b c ha hb hc).2.1,
    Tri.of_low G.ax1 G.ax2 G.ax3 hi hj hk fun a b c ha hb hc => (N a b c ha hb hc).2.2.1,
    Tri.of_low G.ax1 G.ax2 G.ax3 hi hj hk fun a b c ha hb hc => (N a b c ha hb hc).2.2.2.1, ?_⟩
  have lt : ∀ {L : List Nd} (_ : Axis L) {i : ℕ}, i + 1 < L.length → (iv L i).a < (iv L i).b ∧ (iv L i).b < 16384 := fun AX i hi =>
    ⟨(AX.step _ hi).2.2.1, lt_of_le_of_lt (AX.nice _ hi).2.1 (AX.nice _ hi).2.2⟩
  obtain ⟨e1, d1, c1⟩ := G.cred1 i j k hi hj hk hq
  obtain ⟨e2, d2, c2⟩ := G.cred2 i j k hi hj hk hq
  obtain ⟨e3, d3, c3⟩ := G.cred3 i j k hi hj hk hq
  obtain ⟨ν1, n1, m1⟩ := cred_sound (lt G.ax1 hi).1 (lt G.ax1 hi).2 (lt G.ax2 hj).2 (lt G.ax3 hk).2 (fun x hx y hy z hz => D x hx y hy z hz) c1
  obtain ⟨ν2, n2, m2⟩ := cred_sound (lt G.ax2 hj).1 (lt G.ax2 hj).2 (lt G.ax1 hi).2 (lt G.ax3 hk).2 (fun y hy x hx z hz => by
    have := D x hx y hy z hz
    have s : Δ y x z = Δ x y z := by unfold Δ; ring
    rwa [s]) c2
  obtain ⟨ν3, n3, m3⟩ := cred_sound (lt G.ax3 hk).1 (lt G.ax3 hk).2 (lt G.ax1 hi).2 (lt G.ax2 hj).2 (fun z hz x hx y hy => by
    have := D x hx y hy z hz
    have s : Δ z x y = Δ x y z := by unfold Δ; ring
    rwa [s]) c3
  refine ⟨ν1, ν2, ν3, n1, n2, n3, fun x hx y hy z hz => ?_⟩
  have g := curved3 (f := asum) (X := pt L1) (Y := pt L2) (Z := pt L3) hx hy hz (pt_lt G.ax1 hi) (pt_lt G.ax2 hj)
    (fun y hy z hz => m1 y hy z hz)
    (fun x hx z hz => by have := m2 x hx z hz; simp only [asum_swap] at this; exact this)
    (fun x hx y hy => by have := m3 x hx y hy; simp only [asum_rot] at this; exact this)
  refine le_trans (sub_le_sub_right (sub_le_sub_right (sub_le_sub_right ?_ _) _) _) g
  refine lerp3_mono (pos_mem (pt_lt G.ax1 hi) hx) (pos_mem (pt_lt G.ax2 hj) hy) (pos_mem (pt_lt G.ax3 hk) hz) fun a b c ha hb hc => ?_
  have := (N a b c ha hb hc).2.2.2.2
  have r : ((nd L1 a).e + (nd L2 b).e + (nd L3 c).e : ℝ) / 2 ^ 30 = cr L1 a + cr L2 b + cr L3 c := by unfold cr; ring
  rw [r] at this
  show _ ≤ asum (pt L1 a) (pt L2 b) (pt L3 c)
  unfold pt; linarith
end T28.Face
#print axioms T28.Face.AngGrid.cell
