import T28.CovSound
import T28.RefCompareB
import T28.FaceTile

/-! # From the Gram bound of a piece to the hypotheses of the stationary comparison

The labels of the row `R` are those of `conf`. The comparison `T28.Ref.compareB : Compare 1.0915 1.75` is used for all pieces: only the twelve
edges of `longRow` may be long, and the Gram distance is at most `1.75`; the pieces give `gR / 100` for the rounded products. -/
noncomputable section
namespace T28.Cov
open T28.One T28.One.K CaseGeometry T28.Cov.K T28.Ref T28.Ref.Cert
open scoped RealInnerProductSpace

/-! ### The products `t` are those of the reference configuration up to `2^-14` -/
def tN (t : List ℕ) (i j : Label) : ℕ := One.K.fld (t.getD (max i j).val 0) (min i j).val
def refOk (t : List ℕ) (i j : Label) : Bool :=
  Nat.ble 4398046511104 (sN (cls i j) ^ 2 + tN t i j * 134217728 + 134217728) &&
    Nat.ble ((sN (cls i j) + 2) ^ 2 + tN t i j * 134217728) (4398046511104 + 134217728)
/-- the test of the products -/
def RefOk (t : List ℕ) : Prop := ∀ i j : Label, i < j → refOk t i j = true
instance (t) : Decidable (RefOk t) := by unfold RefOk; infer_instance

theorem ref_conf {t : List ℕ} (T : RefOk t) {a b c d : ℝ} (h : Critical a b c d) {i j : Label} (hij : i < j) :
    |⟪conf a b c d i, conf a b c d j⟫ - tau t i j| ≤ 1 / 16384 := by
  obtain ⟨c1, c2⟩ := chord_in h (chord_all i j hij)
  obtain ⟨r1, r2⟩ := Bool.and_eq_true_iff.mp (T i j hij)
  have r1 := Nat.le_of_ble_eq_true r1
  have r2 := Nat.le_of_ble_eq_true r2
  have s := Ref.chord_sq h i j
  have e : tau t i j = (tN t i j : ℝ) / 16384 - 1 := rfl
  change (sN (cls i j) : ℝ) < 2 ^ 20 * chord (conf a b c d) i j at c1
  change 2 ^ 20 * chord (conf a b c d) i j < sN (cls i j) + 2 at c2
  have n : 0 ≤ chord (conf a b c d) i j := norm_nonneg _
  rw [e]
  generalize tN t i j = T at r1 r2
  generalize sN (cls i j) = S at c1 c2 r1 r2
  generalize ⟪conf a b c d i, conf a b c d j⟫ = p at s
  generalize chord (conf a b c d) i j = u at c1 c2 s n
  have r1 : (4398046511104 : ℝ) ≤ (S : ℝ) ^ 2 + T * 134217728 + 134217728 := by exact_mod_cast r1
  have r2 : ((S : ℝ) + 2) ^ 2 + T * 134217728 ≤ 4398046511104 + 134217728 := by exact_mod_cast r2
  have S0 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  have q1 : (S : ℝ) ^ 2 ≤ (2 ^ 20 * u) ^ 2 := pow_le_pow_left₀ S0 c1.le 2
  have q2 : (2 ^ 20 * u) ^ 2 ≤ ((S : ℝ) + 2) ^ 2 := pow_le_pow_left₀ (by positivity) c2.le 2
  rw [mul_pow, s] at q1 q2
  rw [abs_le]
  constructor <;> norm_num at q1 q2 ⊢ <;> linarith

/-- The loss by the rounding is small: `gR / 100 ≤ 1.74` for the products `t` gives `1.75` for the reference. -/
theorem gram_le (gr : gR ≤ 174) {t : List ℕ} (T : RefOk t) {a b c d : ℝ} (h : Critical a b c d) {Y : Config} {σ : Equiv.Perm Label}
    (g : T28.pairs (fun i j => (product Y (σ i) (σ j) - tau t i j) ^ 2) < (gR : ℝ) / 100) : gram (conf a b c d) (Y ∘ σ) ≤ 1.75 := by
  have le : gram (conf a b c d) (Y ∘ σ) ≤ T28.pairs fun i j => 201 / 200 * (product Y (σ i) (σ j) - tau t i j) ^ 2 + 201 / 16384 ^ 2 := by
    refine T28.pairs_mono fun i j hij => ?_
    have r := abs_le.mp (ref_conf T h hij)
    change (product Y (σ i) (σ j) - ⟪conf a b c d i, conf a b c d j⟫) ^ 2 ≤ _
    generalize product Y (σ i) (σ j) = p
    generalize ⟪conf a b c d i, conf a b c d j⟫ = q at r
    generalize tau t i j = t at r
    have e : (q - t) ^ 2 ≤ (1 / 16384) ^ 2 := sq_le_sq' r.1 r.2
    nlinarith [sq_nonneg ((p - t) + 200 * (q - t))]
  have gr : (gR : ℝ) ≤ 174 := by exact_mod_cast gr
  generalize (gR : ℝ) = G at g gr
  rw [pairs_add, pairs_mul, pairs_const] at le
  norm_num at le ⊢
  linarith

/-! ### The windows of the chords -/
/-- Only the edges of `longRow` may be long in the piece. -/
def wdK (R : RW) (st : ℕ) : Bool :=
  allN (fun k => Nat.ble 20 (loS (sta st k)) || adjacent longRow (lb27 (R.es.getD k e00).y) (lb27 (R.es.getD k e00).z)) 78
def edN (R : RW) (i j : Label) : ℕ := idx i.val j.val R.es 0
/-- every edge of the row is in its list of edges -/
def EdOk (R : RW) : Prop := ∀ i j : Label, i < j → ad R i j = true →
    edN R i j < 78 ∧ lb27 (R.es.getD (edN R i j) e00).y = i ∧ lb27 (R.es.getD (edN R i j) e00).z = j
instance (R) : Decidable (EdOk R) := by unfold EdOk; infer_instance

theorem edge_le (h07 : Known) {Y : Config} (hY : minimizes Y) (A : Faceted Y) {i j : Label} (e : A.Edge i j) : chord Y i j ≤ 1.0915 := by
  have cap := h07.s19 Y hY
  have lo : 2 * 0.838 ^ 2 - 1 < ⟪Y i, Y j⟫ :=
    Face.edge_inner A hY.1 (fun n hn => (cap n hn).imp fun i h => lt_trans (by norm_num) h) (h07.s15 Y hY A) (by norm_num) cap e
  have s := Face.chord_sq hY.1.2 i j
  refine (lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_).le
  rw [s]
  norm_num at lo ⊢
  linarith

theorem row_irr : ∀ i : Label, adjacent refRow i i = false := by decide +kernel
theorem row_sym : ∀ i j : Label, adjacent refRow i j = adjacent refRow j i := by decide +kernel
theorem long_sym : ∀ i j : Label, adjacent longRow i j = adjacent longRow j i := by decide +kernel

theorem near_of_cells (h07 : Known) (h09 : S09) {R : RW} (ok : Ok refRow R) (ro : EdOk R) {Y : Config} (hY : minimizes Y) (A : Faceted Y)
    {σ : Equiv.Perm Label} (f : Fits R A σ) {st : ℕ} (c : Cells R st Y σ) (w : wdK R st = true) : Near 1.0915 (Y ∘ σ) := by
  have e : ∀ i j, adjacent A.mask (σ i) (σ j) = adjacent refRow i j := fun i j => (f i j).trans (ok.row i j).symm
  have sh : ∀ i j, i < j → adjacent refRow i j = true → adjacent longRow i j = false → chord Y (σ i) (σ j) ≤ 0.9 := by
    intro i j hij hr hn
    rw [ok.row] at hr
    obtain ⟨hk, e1, e2⟩ := ro i j hij hr
    have cc := c _ hk
    rw [e1, e2] at cc
    rcases Bool.or_eq_true_iff.mp (allN_all w _ hk) with t | t
    · exact cell_le (Nat.le_of_ble_eq_true t) cc
    · rw [e1, e2, hn] at t
      exact absurd t Bool.false_ne_true
  refine near_of_hull h07.s07 h09 h07.s11 hY A e (fun i j hr hl => ?_) fun i j hl => ?_
  · rcases lt_trichotomy i j with q | q | q
    · exact sh i j q hr hl
    · rw [q, row_irr] at hr
      exact absurd hr Bool.false_ne_true
    · have := sh j i q ((row_sym j i).trans hr) ((long_sym j i).trans hl)
      rwa [chord, norm_sub_rev] at this
  · exact edge_le h07 hY A (show adjacent A.mask (σ i) (σ j) = true by rw [e, longRow_edge i j hl])

/-- A piece of the cover of the reference hull: impossible, or with the Gram bound and long edges only in `longRow`. -/
def Fine (R : RW) (t : List ℕ) (st : ℕ) : Prop := Excl R st ∨ (wdK R st = true ∧ Bound R t st)

/-- What is needed of the data of the reference hull: labels of `conf`, products of `conf`. -/
structure RefRow (R : RW) (t : List ℕ) : Prop where
  ok : Ok refRow R
  ed : EdOk R
  tau : RefOk t

/-- **The reference hull**: with a cover by pieces that are impossible or have the Gram bound, every minimizer is near the reference. -/
theorem snear_of_cover (h07 : Known) (h09 : S09) (gr : gR ≤ 174) {R : RW} {t : List ℕ} (rr : RefRow R t)
    {P : List Pc} {M : List Au} {S : List Se} (hM : ∀ m ∈ M, auK R m = true) (hp : ∀ p ∈ P, pcK p = true)
    (hS : ∀ s ∈ S, seK P M s = true) (L : Starts refRow R (S.map Se.c)) (X : ∀ p ∈ P, Fine R t p.st) : SNear := by
  intro Y hY A hA a b c d cr
  obtain ⟨p, hq, σ, f, ce⟩ := cover_sound rr.ok hM hp hS L hY A hA
  rcases X p hq with x | ⟨w, x⟩
  · exact (x Y hY A σ f ce).elim
  · exact ⟨σ, 1.0915, 1.75, compareB, near_of_cells h07 h09 rr.ok rr.ed hY A f ce w, gram_le gr rr.tau cr (x Y hY A σ f ce)⟩
end T28.Cov
#print axioms T28.Cov.snear_of_cover
