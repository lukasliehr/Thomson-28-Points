import T28.OnePieceC
import T28.OneHull
import T28.OneState

/-! # The facts from the two kernel tests -/
noncomputable section
namespace T28.One
open Finset T28.Face T28.Face.K T28.One.K

/-! ### A piece -/
/-- The number of the bound of face `i`. -/
def kk (R : RW) (P : PC) (i : ℕ) : ℕ := kmx P.st (R.fs.getD i f00) (P.kS.getD i 0) (P.kM.getD i 0)
structure PcF (R : RW) (t : List ℕ) (P : PC) (w X : ℕ) : Prop where
  lam : P.m ≤ P.p.lam
  wf : ∀ k < 78, Wf (sta P.st k)
  fS : fvOK (fvS P.p) r0 rowS = true
  fL : fvOK (fvL P.p) rl0 rowL = true
  sh : ∀ i < 52, noL (sta P.st ((R.fs.getD i f00).ey / 2)) = true ∧ noL (sta P.st ((R.fs.getD i f00).ez / 2)) = true
  val : valOK P.m P.n P.e P.d (∑ i ∈ range 52, kk R P i) = true
  con : conOK P.n P.h t P.trs P.e = true
  len : P.Rs.length = 7
  deg : degs P.n P.h t 1 P.Rs P.trs = true
  far : ∀ i < 28, ∀ j < i, ad R i j = false → farOK ot (la (P.h.getD i 0) j) (lb (P.h.getD i 0) j) = true
  op : ∀ k < 78, OpX P.p P.h P.st (R.es.getD k e00) k
  ed : ∀ k < 78, EdX P.p P.h w X P.st (R.es.getD k e00) k k
  faS : ∀ i < 52, noS (sta P.st ((R.fs.getD i f00).ex / 2)) = false → GoodS P.p P.m (fa w X P.d (R.fs.getD i f00) (P.kS.getD i 0))
  faL : ∀ i < 52, noL (sta P.st ((R.fs.getD i f00).ex / 2)) = false → GoodL P.p P.m (fa w X P.d (R.fs.getD i f00) (P.kM.getD i 0))

theorem mX0_eq : mX0 = mX := by decide +kernel
theorem bX0_eq : bX0 = bX := by decide +kernel
theorem pieceB_eq (R : RW) (t : List ℕ) (P : PC) : pieceB R t P = pieceK mX bX R t P := by unfold pieceB; rw [mX0_eq, bX0_eq]

/-- The parts of the test; the constants are variables here, so that nothing is evaluated. -/
theorem pieceK_split {mX bX : ℕ} {R : RW} {t : List ℕ} {P : PC} (H : pieceK mX bX R t P = true) : ∃ o w, o = on1 61 ∧ w = 2 ^ 3904 ∧
    (((P.m ≤ P.p.lam ∧ ∀ k < 78, Wf (sta P.st k)) ∧ fvOK (fvS P.p) r00 rowS = true ∧ fvOK (fvL P.p) rl00 rowL = true) ∧
      (List.all R.fs (shK P.st) = true ∧ P.kS.length = 52 ∧ P.kM.length = 52) ∧ valOK P.m P.n P.e P.d (ksm P.st R.fs P.kS P.kM) = true ∧
      (conOK P.n P.h t P.trs P.e = true ∧ P.Rs.length = 7 ∧ degs P.n P.h t 1 P.Rs P.trs = true) ∧
      (prs R P.h = true ∧ opps P.p P.h P.st R.es 0 = true)) ∧
    edsK mX bX o w (svOf (fvS P.p) rowS) (svOf (fvL P.p) rowL) P.h P.st P.x R.es 0 (fun X =>
      fcs noS w X P.d P.st R.fs P.kS (fun l => allS P.p P.m rawS cfS c40 mX bX top40 l) &&
      fcs noL w X P.d P.st R.fs P.kM (fun l => allL' P.p P.m rawL cfL c40 c21 mX bX W0 rp61 top61 l)) = true := by
  have eP : Nat.pow 2 3904 = 2 ^ 3904 := Nat.pow_eq
  unfold pieceK at H
  generalize Nat.pow 2 3904 = w at H eP
  generalize on1 61 = o at H ⊢
  have ⟨a, H⟩ := band2 H
  have ⟨b, H⟩ := band2 H
  have ⟨c, H⟩ := band2 H
  have ⟨d, H⟩ := band2 H
  have ⟨e, f⟩ := band2 H
  rw [svK_eq, svK_eq, T28.Face.force_eq, T28.Face.force_eq] at f
  simp only [Bool.and_eq_true] at a b d e
  exact ⟨o, w, rfl, eP, ⟨⟨⟨Nat.le_of_ble_eq_true a.1.1, fun k hk => stK_sound (allN_sound a.1.2 k hk)⟩, a.2⟩, ⟨b.1, Nat.eq_of_beq_eq_true b.2.1, Nat.eq_of_beq_eq_true b.2.2⟩, c,
    ⟨d.1, Nat.eq_of_beq_eq_true d.2.1, d.2.2⟩, e⟩, f⟩

theorem pieceB_sound {R : RW} {t : List ℕ} {P : PC} (l1 : R.es.length = 78) (l2 : R.fs.length = 52) (H : pieceB R t P = true) :
    ∃ w X, w = 2 ^ 3904 ∧ PcF R t P w X := by
  rw [pieceB_eq] at H
  obtain ⟨o, w, eo, eP, ⟨⟨⟨h1, hw⟩, h2, h3⟩, ⟨h4, k1, k2⟩, h7, ⟨h8, h9, h10⟩, h11, h12⟩, H⟩ := pieceK_split H
  rw [on1_61] at eo
  have h2 : fvOK (fvS P.p) r0 rowS = true := h2
  have h3 : fvOK (fvL P.p) rl0 rowL = true := h3
  obtain ⟨X, H, ed⟩ := edsK_sound eo eP h2 h3 (by rw [l1]; simpa using hw) H
  rw [Bool.and_eq_true] at H
  obtain ⟨l, g1, m1⟩ := fcs_sound H.1
  obtain ⟨l', g2, m2⟩ := fcs_sound H.2
  rw [l2] at m1 m2
  rw [l1] at ed
  have op := opps_sound h12
  rw [l1] at op
  refine ⟨w, X, eP, ⟨h1, hw, h2, h3, fun i hi => ?_, ?_, h8, h9, h10, fun i hi j hj n => prs_sound h11 hi hj n,
    fun k hk => by simpa using op k hk, fun k hk => by simpa using ed k hk, fun i hi n => ⟨l, g1, m1 i hi n⟩, fun i hi n => ⟨l', g2, m2 i hi n⟩⟩⟩
  · have := List.all_eq_true.mp h4 (R.fs.getD i f00) (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
    unfold shK at this
    rw [Bool.and_eq_true] at this
    exact this
  · rw [ksm_eq _ (by omega) (by omega), l2] at h7
    exact h7

/-! ### A hull -/
theorem isF_sound {R : RW} (l2 : R.fs.length = 52) {c : ℕ} (h : isF R c = true) : ∃ i < 52, cod (R.fs.getD i f00) = c := by
  obtain ⟨F, m, e⟩ := List.any_eq_true.mp h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp m
  exact ⟨i, by omega, by rw [List.getD_eq_getElem _ _ hi]; exact Nat.eq_of_beq_eq_true e⟩
/-- the place `c` belongs to the side `y z` seen from `x` -/
def Plc (E : List Ed) (x y z c : ℕ) : Prop := idx (min y z) (max y z) E 0 = c / 2 ∧ x = if c % 2 = 0 then (E.getD (c / 2) e00).x else (E.getD (c / 2) e00).x'
theorem plc_sound {E : List Ed} {x y z c : ℕ} (h : plc E x y z c = true) : Plc E x y z c := by
  simp only [plc, Bool.and_eq_true] at h
  have h1 := Nat.eq_of_beq_eq_true h.1
  have h2 := Nat.eq_of_beq_eq_true h.2
  rw [h1] at h2
  refine ⟨h1, h2.trans ?_⟩
  change (bif Nat.beq (c % 2) 0 then (E.getD (c / 2) e00).x else (E.getD (c / 2) e00).x') = _
  rcases Nat.mod_two_eq_zero_or_one c with m | m <;> rw [m] <;> rfl
structure RowF (R : RW) : Prop where
  l1 : R.es.length = 78
  l2 : R.fs.length = 52
  es : ∀ z < 28, ∀ y < z, ad R z y = true → idx y z R.es 0 < 78 ∧ (R.es.getD (idx y z R.es 0) e00).y = y ∧ (R.es.getD (idx y z R.es 0) e00).z = z ∧
    ∀ x < 28, ad R x y = true → ad R x z = true → x = (R.es.getD (idx y z R.es 0) e00).x ∨ x = (R.es.getD (idx y z R.es 0) e00).x'
  ee : ∀ k < 78, (R.es.getD k e00).x ≠ (R.es.getD k e00).x' ∧ (∃ i < 52, cod (R.fs.getD i f00) = cod ⟨(R.es.getD k e00).x, (R.es.getD k e00).y, (R.es.getD k e00).z, 0, 0, 0⟩) ∧
    ∃ i < 52, cod (R.fs.getD i f00) = cod ⟨(R.es.getD k e00).x', (R.es.getD k e00).y, (R.es.getD k e00).z, 0, 0, 0⟩
  ff : ∀ i < 52, ((R.fs.getD i f00).x < 28 ∧ (R.fs.getD i f00).y < 28 ∧ (R.fs.getD i f00).z < 28) ∧
    ((R.fs.getD i f00).x ≠ (R.fs.getD i f00).y ∧ (R.fs.getD i f00).x ≠ (R.fs.getD i f00).z ∧ (R.fs.getD i f00).y ≠ (R.fs.getD i f00).z) ∧
    (ad R (R.fs.getD i f00).x (R.fs.getD i f00).y = true ∧ ad R (R.fs.getD i f00).x (R.fs.getD i f00).z = true ∧ ad R (R.fs.getD i f00).y (R.fs.getD i f00).z = true) ∧
    Plc R.es (R.fs.getD i f00).x (R.fs.getD i f00).y (R.fs.getD i f00).z (R.fs.getD i f00).ex ∧
    Plc R.es (R.fs.getD i f00).y (R.fs.getD i f00).x (R.fs.getD i f00).z (R.fs.getD i f00).ey ∧
    Plc R.es (R.fs.getD i f00).z (R.fs.getD i f00).x (R.fs.getD i f00).y (R.fs.getD i f00).ez
  dd : ∀ i < 52, ∀ j < 52, cod (R.fs.getD i f00) = cod (R.fs.getD j f00) → i = j

theorem nbeq {a b : ℕ} (h : (!Nat.beq a b) = true) : a ≠ b := fun e => by subst e; simp at h
theorem rowK_sound {R : RW} (h : rowK R = true) : RowF R := by
  unfold rowK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨a, b⟩, c, d, e, f, -⟩ := h
  have a := Nat.eq_of_beq_eq_true a
  have b := Nat.eq_of_beq_eq_true b
  refine ⟨a, b, fun z hz y hy g => ?_, fun k hk => ?_, fun i hi => ?_, fun i hi j hj E => ?_⟩
  · have c := allN_sound (allN_sound c z hz) y hy
    rw [g, Bool.not_true, Bool.false_or, edR] at c
    simp only [Bool.and_eq_true] at c
    obtain ⟨c1, ⟨c2, c3⟩, c4⟩ := c
    refine ⟨Nat.le_of_ble_eq_true c1, Nat.eq_of_beq_eq_true c2, Nat.eq_of_beq_eq_true c3, fun x hx g1 g2 => ?_⟩
    have c4 := allN_sound c4 x hx
    rw [g1, g2, Bool.and_true, Bool.not_true, Bool.false_or, Bool.or_eq_true] at c4
    exact c4.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
  · have d := allN_sound d k hk
    simp only [esR, Bool.and_eq_true] at d
    exact ⟨nbeq d.2.1, isF_sound b d.2.2.1, isF_sound b d.2.2.2⟩
  · have e := allN_sound e i hi
    simp only [fsR, Bool.and_eq_true] at e
    obtain ⟨⟨e1, e2, e3⟩, ⟨n1, n2, n3⟩, ⟨g1, g2, g3⟩, p1, p2, p3⟩ := e
    exact ⟨⟨Nat.le_of_ble_eq_true e1, Nat.le_of_ble_eq_true e2, Nat.le_of_ble_eq_true e3⟩, ⟨nbeq n1, nbeq n2, nbeq n3⟩, ⟨g1, g2, g3⟩,
      plc_sound p1, plc_sound p2, plc_sound p3⟩
  · rcases lt_trichotomy i j with l | l | l
    · exact absurd E.symm (nbeq (allN_sound (allN_sound f j hj) i l))
    · exact l
    · exact absurd E (nbeq (allN_sound (allN_sound f i hi) j l))

/-! ### States and nodes -/
theorem noS_f {s : ℕ} (h : 21 < hiS s) : noS s = false := Bool.eq_false_iff.mpr fun e => by have := Nat.le_of_ble_eq_true e; omega
theorem noL_f {s : ℕ} (h : loS s < 20) : noL s = false := Bool.eq_false_iff.mpr fun e => by have := Nat.le_of_ble_eq_true e; omega
theorem noL_t {s : ℕ} (h : noL s = true) : 20 ≤ loS s := Nat.le_of_ble_eq_true h
theorem nod_L {i : ℕ} (h : i < 21) : nod i = pt axL i := by unfold nod nx pt; rw [if_pos h]
theorem nod_S {i : ℕ} (h : 21 ≤ i) : nod i = pt axS (i - 21) := by unfold nod nx pt; rw [if_neg (by omega)]
end T28.One
#print axioms T28.One.pieceB_sound
#print axioms T28.One.rowK_sound
