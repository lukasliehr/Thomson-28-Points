import T28.RefRoot

/-! Chords of the reference configuration at the critical point. -/

namespace T28.Ref
open Finset CAP CAP.Interval CaseGeometry
open scoped RealInnerProductSpace
noncomputable section
variable {a b c d : ℝ}

theorem _root_.T28.Critical.inQ (h : Critical a b c d) : InQ (P a b c d) := (critical_P.mp h).1
theorem _root_.T28.Critical.near (h : Critical a b c d) : EnvRel pr bi envNear (P a b c d) :=
  near_env (critical_P.mp h).1 (critical_P.mp h).2

/-- The enclosures of the inner products. -/
theorem fenc_inner (h : Critical a b c d) (i j : Fin 28) :
    FEnc pr bi (bdot ops envNear (ob i) (ob j) (tn2 i j) (sg2 i j)).v ⟪conf a b c d i, conf a b c d j⟫ := by
  have e := inner_conf (P a b c d) i j
  change ⟪conf a b c d i, conf a b c d j⟫ = _ at e
  rw [e]
  exact (has_dot h.near (ob i) (ob j) (tn2 i j) (sg2 i j)).rel.v

private def test (i j : ℕ) (u : Ball) : Bool :=
  ltQ pr bi u 24689 31250 && cond (isEdge i j) (gtQ pr bi u 334351 500000) (ltQ pr bi u 218039 500000)

private theorem pair_check_eq : pairCheck = pairsAll 28 (fun i j => test i j
    (frcN (ob i) fun o => frcN (ob j) fun q => frcN (tn2 i j) fun t => frcN (sg2 i j) fun s => (bdot ops envNear o q t s).v)) := rfl

private theorem test_ok {i j : ℕ} (hij : i < j) (hj : j < 28) :
    test i j (bdot ops envNear (ob i) (ob j) (tn2 i j) (sg2 i j)).v = true := by
  have c := pairsAll_sound (pair_check_eq.symm.trans pair_ok) hij hj
  rw [frcN_eq, frcN_eq, frcN_eq, frcN_eq] at c
  exact c

private theorem test_sound {i j : ℕ} {u : Ball} {x : ℝ} (hu : FEnc pr bi u x) (c : test i j u = true) :
    x < 24689 / 31250 ∧ (isEdge i j = true → 334351 / 500000 < x) ∧ (isEdge i j = false → x < 218039 / 500000) := by
  rw [test, Bool.and_eq_true] at c
  refine ⟨?_, fun e => ?_, fun e => ?_⟩
  · exact_mod_cast ltQ_sound (by norm_num) c.1 hu
  · have c2 := c.2
    rw [e] at c2
    exact_mod_cast gtQ_sound (by norm_num) c2 hu
  · have c2 := c.2
    rw [e] at c2
    exact_mod_cast ltQ_sound (by norm_num) c2 hu

theorem pairs (h : Critical a b c d) {i j : Fin 28} (hij : i < j) :
    ⟪conf a b c d i, conf a b c d j⟫ < 24689 / 31250 ∧
    (isEdge i j = true → 334351 / 500000 < ⟪conf a b c d i, conf a b c d j⟫) ∧
    (isEdge i j = false → ⟪conf a b c d i, conf a b c d j⟫ < 218039 / 500000) :=
  test_sound (fenc_inner h i j) (test_ok hij j.isLt)

theorem unit (a b c d : ℝ) (i : Fin 28) : ‖conf a b c d i‖ = 1 := conf_unit (P a b c d) i

theorem _root_.T28.Critical.unit (_ : Critical a b c d) (i : Fin 28) : ‖conf a b c d i‖ = 1 := Ref.unit a b c d i

theorem chord_sq (h : Critical a b c d) (i j : Fin 28) :
    chord (conf a b c d) i j ^ 2 = 2 - 2 * ⟪conf a b c d i, conf a b c d j⟫ := by
  rw [chord, norm_sub_sq_real, h.unit, h.unit]; ring

theorem chord_comm (Y : Config) (i j : Fin 28) : chord Y i j = chord Y j i := norm_sub_rev _ _

/-- All chords exceed 0.648. -/
theorem _root_.T28.Critical.chord_gt (h : Critical a b c d) {i j : Fin 28} (hij : i ≠ j) : 0.648 < chord (conf a b c d) i j := by
  wlog hl : i < j generalizing i j
  · rw [chord_comm]; exact this hij.symm (lt_of_le_of_ne (not_lt.mp hl) hij.symm)
  have p := (pairs h hl).1
  have s := chord_sq h i j
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  change _ < chord (conf a b c d) i j ^ 2
  rw [s]; norm_num; linarith

/-- The chords of the 78 edges are below 0.814. -/
theorem _root_.T28.Critical.edge_lt (h : Critical a b c d) {i j : Fin 28} (hij : i ≠ j)
    (e : adjacent refRow i j = true) : chord (conf a b c d) i j < 0.814 := by
  wlog hl : i < j generalizing i j
  · rw [chord_comm]
    exact this hij.symm (by rw [refRow_symm]; exact e) (lt_of_le_of_ne (not_lt.mp hl) hij.symm)
  have p := (pairs h hl).2.1 (by rw [isEdge_row]; exact e)
  have s := chord_sq h i j
  refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
  rw [s]; norm_num; linarith

/-- All other chords are above 1.062. -/
theorem _root_.T28.Critical.nonedge_gt (h : Critical a b c d) {i j : Fin 28} (hij : i ≠ j)
    (e : adjacent refRow i j = false) : 1.062 < chord (conf a b c d) i j := by
  wlog hl : i < j generalizing i j
  · rw [chord_comm]
    exact this hij.symm (by rw [refRow_symm]; exact e) (lt_of_le_of_ne (not_lt.mp hl) hij.symm)
  have p := (pairs h hl).2.2 (by rw [isEdge_row]; exact e)
  have s := chord_sq h i j
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  change _ < chord (conf a b c d) i j ^ 2
  rw [s]; norm_num; linarith

theorem _root_.T28.Critical.admissible (h : Critical a b c d) : admissible (conf a b c d) := by
  refine ⟨fun i j e => by_contra fun hij => ?_, h.unit⟩
  have c := h.chord_gt hij
  rw [chord, e, sub_self, norm_zero] at c
  norm_num at c

theorem _root_.T28.Critical.energy_lt (h : Critical a b c d) : F a b c d < 310.49154235821 := by
  refine (digits h).2.2.2.2.2.2.2.2.2.trans ?_
  norm_num [e0]

theorem _root_.T28.Critical.energy_lt_U (h : Critical a b c d) : F a b c d < U := by
  refine h.energy_lt.trans ?_
  norm_num [U]

/-- There is an admissible configuration with energy below the threshold `U`. -/
theorem exists_below : ∃ X : Config, admissible X ∧ energy X < U := by
  obtain ⟨a, b, c, d, h⟩ := exists_critical
  exact ⟨conf a b c d, h.admissible, h.energy_lt_U⟩

/-- A minimizer has energy below `U`: the first part of `S07`. -/
theorem _root_.T28.minimizes.energy_lt_U {Y : Config} (hY : minimizes Y) : energy Y < U := by
  obtain ⟨X, h1, h2⟩ := exists_below
  exact (hY.2 X h1).trans_lt h2

end
end T28.Ref
