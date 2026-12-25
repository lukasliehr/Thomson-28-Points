import T28.CovSound
import T28.HullCertPState

/-! # From the list of long and short edges to the start boxes

The tree of a hull (`HC1.row_list`) gives `RowList r es K`: every minimizer with the hull `r` has, after a relabelling, the edges of the first mask of an
entry of `K` longer than `0.9` and those of the second mask at most `0.9`; about the other edges it says nothing. A start box belongs to an entry
if it holds the interval of all long chords, of all chords up to `0.9`, or of all chords for these three kinds of edges. -/
noncomputable section
namespace T28.Cov
open T28.One T28.One.K CaseGeometry T28.Cov.K

theorem cell_all {Y : Config} {y z : Label} : Cell ful Y y z := by
  rcases le_or_gt (chord Y y z) 0.9 with h | h
  · exact Cell.mono (s := iv 21 60) (by decide) (by decide) (by decide) (by decide) (cell_short h)
  · exact Cell.mono (s := iv 0 20) (by decide) (by decide) (by decide) (by decide) (cell_long h)

/-- the pair is the edge, in one of the two orders -/
def samE (e : Ed) (a : Label × Label) : Bool := (Nat.beq a.1.val e.y && Nat.beq a.2.val e.z) || (Nat.beq a.1.val e.z && Nat.beq a.2.val e.y)
/-- the place of an edge in the list -/
def posE (es : List (Label × Label)) (e : Ed) : ℕ := es.findIdx (samE e)
/-- the interval that the entry `p` gives for the edge with the number `q` -/
def ivE (p : ℕ × ℕ) (q : ℕ) : ℕ := bif p.1.testBit q then lgc else bif p.2.testBit q then dfl else ful
/-- the test of a start box for an entry of the list -/
def boxK (R : RW) (es : List (Label × Label)) (p : ℕ × ℕ) (c : ℕ) : Bool :=
  allN (fun k => (Nat.blt (R.es.getD k e00).y 28 && Nat.blt (R.es.getD k e00).z 28) && (Nat.ble (hiS (sta c k)) 60 &&
    (match es[posE es (R.es.getD k e00)]? with | some a => samE (R.es.getD k e00) a | none => false) && leS (ivE p (posE es (R.es.getD k e00))) (sta c k))) 78

theorem ivE_cell {p : ℕ × ℕ} {q : ℕ} {Y : Config} {y z : Label} (h1 : p.1.testBit q = true → 0.9 < chord Y y z)
    (h2 : p.2.testBit q = true → chord Y y z ≤ 0.9) : Cell (ivE p q) Y y z ∧ loS (ivE p q) < hiS (ivE p q) := by
  unfold ivE
  cases e1 : p.1.testBit q
  · cases e2 : p.2.testBit q
    · exact ⟨cell_all, by decide⟩
    · exact ⟨cell_short (h2 e2), by decide⟩
  · exact ⟨cell_long (h1 e1), show loS lgc < hiS lgc by decide⟩

/-- **The start boxes of a list of long and short edges.** -/
theorem Starts.of_rowList {r : ℕ} {R : RW} (ok : Ok r R) {es : List (Label × Label)} {K : List (ℕ × ℕ)} {L : List ℕ} (H : HC1.RowList r es K)
    (h : ∀ p ∈ K, ∃ c ∈ L, boxK R es p c = true) : Starts r R L := by
  intro Y hY A hA
  obtain ⟨σ, hσ, p, hp, m⟩ := H Y hY A hA
  obtain ⟨c, hc, t⟩ := h p hp
  refine ⟨c, hc, σ, fun i j => (hσ i j).trans (ok.row i j), fun k hk => ?_⟩
  obtain ⟨t1, t2⟩ := Bool.and_eq_true_iff.mp (allN_all t k hk)
  obtain ⟨l1, l2⟩ := Bool.and_eq_true_iff.mp t1
  obtain ⟨t3, t4⟩ := Bool.and_eq_true_iff.mp t2
  obtain ⟨t5, t6⟩ := Bool.and_eq_true_iff.mp t3
  obtain ⟨t7, t8⟩ := Bool.and_eq_true_iff.mp t4
  have l1 := Nat.blt_eq.mp l1
  have l2 := Nat.blt_eq.mp l2
  generalize R.es.getD k e00 = e at *
  generalize posE es e = q at *
  cases he : es[q]? with
  | none => rw [he] at t6; exact absurd t6 Bool.false_ne_true
  | some a =>
    rw [he] at t6
    obtain ⟨m1, m2⟩ := m q a.1 a.2 he
    have com : chord Y (σ a.2) (σ a.1) = chord Y (σ a.1) (σ a.2) := norm_sub_rev _ _
    have v1 : (lb27 e.y).val = e.y := Nat.mod_eq_of_lt l1
    have v2 : (lb27 e.z).val = e.z := Nat.mod_eq_of_lt l2
    have key : Cell (ivE p q) Y (σ (lb27 e.y)) (σ (lb27 e.z)) ∧ loS (ivE p q) < hiS (ivE p q) := by
      rcases Bool.or_eq_true_iff.mp t6 with g | g
      · obtain ⟨g1, g2⟩ := Bool.and_eq_true_iff.mp g
        rw [show lb27 e.y = a.1 from Fin.ext (v1.trans (Nat.eq_of_beq_eq_true g1).symm), show lb27 e.z = a.2 from Fin.ext (v2.trans (Nat.eq_of_beq_eq_true g2).symm)]
        exact ivE_cell m1 m2
      · obtain ⟨g1, g2⟩ := Bool.and_eq_true_iff.mp g
        rw [show lb27 e.z = a.1 from Fin.ext (v2.trans (Nat.eq_of_beq_eq_true g1).symm), show lb27 e.y = a.2 from Fin.ext (v1.trans (Nat.eq_of_beq_eq_true g2).symm)]
        exact ivE_cell (fun b => com ▸ m1 b) (fun b => com ▸ m2 b)
    exact Cell.mono key.2 (Nat.le_of_ble_eq_true t7) (Nat.le_of_ble_eq_true t8) (Nat.le_of_ble_eq_true t5) key.1
end T28.Cov
#print axioms T28.Cov.Starts.of_rowList
