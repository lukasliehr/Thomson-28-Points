import T28.TwoS07
import T28.TwoLens
import T28.TwoThreeGroups
import T28.TwoCorners
import T28.TwoGap0
import T28.TwoGap1
import T28.TwoGap2
import T28.TwoGap3
import T28.TwoGap4
import T28.TwoGap5

/-! A09: two points of a minimizer at a chord between 0.876 and 1.120 have a common contact. Above 1.030 at most two points
(one on each side) can have both chords at most 0.944, or 0.960. -/
noncomputable section
namespace T28.Two
open Finset T28.CaseGeometry Zonal
open scoped RealInnerProductSpace

theorem gap0_p : gap0.p0 :: gap0.rows.map PairRow.p = serP ∧ gap0.S = serS := by decide +kernel
theorem gap1_p : gap1.p0 :: gap1.rows.map PairRow.p = serP ∧ gap1.S = serS := by decide +kernel
theorem gap2_p : gap2.p0 :: gap2.rows.map PairRow.p = serP ∧ gap2.S = serS := by decide +kernel
theorem gap3_p : gap3.p0 :: gap3.rows.map PairRow.p = serP ∧ gap3.S = serS := by decide +kernel
theorem gap4_p : gap4.p0 :: gap4.rows.map PairRow.p = serP ∧ gap4.S = serS := by decide +kernel
theorem gap5_p : gap5.p0 :: gap5.rows.map PairRow.p = serP ∧ gap5.S = serS := by decide +kernel
theorem gap0_free : ∀ m < 5, pairFree gap0G gap0 m = true := by
  intro m hm; interval_cases m
  · exact gap0_free0
  · exact gap0_free1
  · exact gap0_free2
  · exact gap0_free3
  · exact gap0_free4
theorem gap1_free : ∀ m < 5, pairFree gap1G gap1 m = true := by
  intro m hm; interval_cases m
  · exact gap1_free0
  · exact gap1_free1
  · exact gap1_free2
  · exact gap1_free3
  · exact gap1_free4
theorem gap2_free : ∀ m < 5, pairFree gap2G gap2 m = true := by
  intro m hm; interval_cases m
  · exact gap2_free0
  · exact gap2_free1
  · exact gap2_free2
  · exact gap2_free3
  · exact gap2_free4
theorem gap3_free : ∀ m < 5, pairFree gap3G gap3 m = true := by
  intro m hm; interval_cases m
  · exact gap3_free0
  · exact gap3_free1
  · exact gap3_free2
  · exact gap3_free3
  · exact gap3_free4
theorem gap4_free_0 : ∀ m < 5, pairFree gap4G0 (gap4.withKap gap4K1) m = true := by
  intro m hm; interval_cases m
  · exact gap4_free00
  · exact gap4_free01
  · exact gap4_free02
  · exact gap4_free03
  · exact gap4_free04
theorem gap4_free_1 : ∀ m < 5, pairFree gap4G1 (gap4.withKap gap4K2) m = true := by
  intro m hm; interval_cases m
  · exact gap4_free10
  · exact gap4_free11
  · exact gap4_free12
  · exact gap4_free13
  · exact gap4_free14
theorem gap5_free_0 : ∀ m < 5, pairFree gap5G0 (gap5.withKap gap5K1) m = true := by
  intro m hm; interval_cases m
  · exact gap5_free00
  · exact gap5_free01
  · exact gap5_free02
  · exact gap5_free03
  · exact gap5_free04
theorem gap5_free_1 : ∀ m < 5, pairFree gap5G1 (gap5.withKap gap5K2) m = true := by
  intro m hm; interval_cases m
  · exact gap5_free10
  · exact gap5_free11
  · exact gap5_free12
  · exact gap5_free13
  · exact gap5_free14

section
variable {Y : Config} {i j : Label}

/-- The situation: a pair with a chord in `[d0, d1]` without common contact. -/
structure Lone (Y : Config) (i j : Label) (d0 d1 : ℝ) : Prop where
  min : minimizes Y
  ij : i ≠ j
  sep : ∀ a b, a ≠ b → 0.562 < ‖Y a - Y b‖
  no : ∀ z, z ≠ i → z ≠ j → 0.9 < ‖Y i - Y z‖ ∨ 0.9 < ‖Y j - Y z‖
  lo : d0 ≤ ‖Y i - Y j‖
  hi : ‖Y i - Y j‖ ≤ d1

theorem Lone.opposite {d0 d1 : ℝ} (L : Lone Y i j d0 d1) {X H a : ℤ} {cuts : List ℤ} {R Q : Rect}
    (h : cornersOK X H R Q a cuts = true) (R0 : 0 ≤ R.r0 ∧ 0 ≤ R.s0) (Q0 : 0 ≤ Q.r0 ∧ 0 ≤ Q.s0) (p0 : 0 < d0) (p1 : d1 < 2)
    (ha : (a : ℝ) ≤ 1000000 * d0 ^ 2) (hb : 1000000 * d1 ^ 2 ≤ last a cuts) {n : V} (hn : ‖n‖ = 1) (ni : ⟪n, Y i⟫ = 0) (nj : ⟪n, Y j⟫ = 0)
    {z z' : Label} (zz : z ≠ z') (rz : R.has ‖Y i - Y z‖ ‖Y j - Y z‖ ∨ R.has ‖Y j - Y z‖ ‖Y i - Y z‖)
    (rz' : Q.has ‖Y i - Y z'‖ ‖Y j - Y z'‖ ∨ Q.has ‖Y j - Y z'‖ ‖Y i - Y z'‖) : ⟪n, Y z⟫ * ⟪n, Y z'⟫ < 0 := by
  by_contra c
  have hy := L.min.1.2
  have l := pow_le_pow_left₀ p0.le L.lo 2
  have u := pow_le_pow_left₀ (norm_nonneg _) L.hi 2
  have p2 : 0 < d0 ^ 2 := by positivity
  have p3 : d1 ^ 2 < 4 := by nlinarith [p0.trans_le (L.lo.trans L.hi)]
  exact absurd (L.sep z z' zz) (not_lt.mpr (same_side h R0 Q0 (hy i) (hy j) hn (hy z) (hy z') ni nj (by linarith) (by linarith)
    (by linarith) (by linarith) (not_lt.mp c) rz rz'))

/-- At most two points have both chords at most `b`. -/
theorem Lone.two {d0 d1 : ℝ} (L : Lone Y i j d0 d1) {X H a b : ℤ} {cuts : List ℤ}
    (h : cornersOK X H ⟨562, b, 900, b⟩ ⟨562, b, 900, b⟩ a cuts = true) (p0 : 0 < d0) (p1 : d1 < 2)
    (ha : (a : ℝ) ≤ 1000000 * d0 ^ 2) (hb : 1000000 * d1 ^ 2 ≤ last a cuts) {n : V} (hn : ‖n‖ = 1) (ni : ⟪n, Y i⟫ = 0) (nj : ⟪n, Y j⟫ = 0) :
    ∃ z z', z ≠ z' ∧ z ≠ i ∧ z ≠ j ∧ z' ≠ i ∧ z' ≠ j ∧
      ∀ w, w ≠ i → w ≠ j → w ≠ z → w ≠ z' → (b : ℝ) < 1000 * ‖Y i - Y w‖ ∨ (b : ℝ) < 1000 * ‖Y j - Y w‖ := by
  classical
  let I : Finset Label := {i, j}ᶜ
  have mI : ∀ z, z ∈ I ↔ z ≠ i ∧ z ≠ j := fun z => by simp [I]
  let T := I.filter fun z => 1000 * ‖Y i - Y z‖ ≤ b ∧ 1000 * ‖Y j - Y z‖ ≤ b
  have has : ∀ z ∈ T, (⟨562, b, 900, b⟩ : Rect).has ‖Y i - Y z‖ ‖Y j - Y z‖ ∨ (⟨562, b, 900, b⟩ : Rect).has ‖Y j - Y z‖ ‖Y i - Y z‖ := by
    intro z hz
    obtain ⟨iz, h1, h2⟩ := mem_filter.mp hz
    obtain ⟨zi, zj⟩ := (mI z).mp iz
    have s1 := L.sep i z zi.symm
    have s2 := L.sep j z zj.symm
    rcases L.no z zi zj with c | c
    · right; refine ⟨?_, h2, ?_, h1⟩ <;> push_cast <;> linarith
    · left; refine ⟨?_, h1, ?_, h2⟩ <;> push_cast <;> linarith
  have opp : ∀ z ∈ T, ∀ z' ∈ T, z ≠ z' → ⟪n, Y z⟫ * ⟪n, Y z'⟫ < 0 := fun z hz z' hz' zz =>
    L.opposite h ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ p0 p1 ha hb hn ni nj zz (has z hz) (has z' hz')
  have card : T.card ≤ 2 := by
    by_contra c
    obtain ⟨x, hx, y, hy, z, hz, xy, xz, yz⟩ := two_lt_card.mp (not_le.mp c)
    have a1 := opp x hx y hy xy
    have a2 := opp x hx z hz xz
    have a3 := opp y hy z hz yz
    nlinarith [mul_pos_of_neg_of_neg a1 a2, mul_nonneg (sq_nonneg ⟪n, Y x⟫) (neg_nonneg.mpr a3.le)]
  obtain ⟨W, TW, WI, cW⟩ := exists_subsuperset_card_eq (filter_subset _ _ : T ⊆ I) card (by rw [others_card L.ij]; norm_num)
  obtain ⟨z, z', zz, rfl⟩ := card_eq_two.mp cW
  have hz := (mI z).mp (WI (by simp))
  have hz' := (mI z').mp (WI (by simp))
  refine ⟨z, z', zz, hz.1, hz.2, hz'.1, hz'.2, fun w wi wj wz wz' => ?_⟩
  by_contra c
  push Not at c
  have := TW (mem_filter.mpr ⟨(mI w).mpr ⟨wi, wj⟩, c⟩)
  simp only [mem_insert, mem_singleton] at this
  exact this.elim wz wz'

theorem Lone.inner {d0 d1 : ℝ} (L : Lone Y i j d0 d1) (p0 : 0 < d0) :
    1 - d1 ^ 2 / 2 ≤ ⟪Y i, Y j⟫ ∧ ⟪Y i, Y j⟫ ≤ 1 - d0 ^ 2 / 2 := by
  have l := pow_le_pow_left₀ p0.le L.lo 2
  have u := pow_le_pow_left₀ (norm_nonneg _) L.hi 2
  rw [inner_eq_chord L.min.1.2 i j]
  constructor <;> linarith

theorem Lone.normal {d0 d1 : ℝ} (_ : Lone Y i j d0 d1) : ∃ n : V, ‖n‖ = 1 ∧ ⟪n, Y i⟫ = 0 ∧ ⟪n, Y j⟫ = 0 := by
  obtain ⟨v, v0, vi, vj⟩ := orthogonal_two (Y i) (Y j)
  refine ⟨‖v‖⁻¹ • v, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.mpr v0).ne']
  · rw [real_inner_smul_left, vi, mul_zero]
  · rw [real_inner_smul_left, vj, mul_zero]

/-- The region of a point: one chord at least 0.562 and the other above `b`. -/
theorem Lone.region {d0 d1 : ℝ} (L : Lone Y i j d0 d1) {z : Label} (zi : z ≠ i) (zj : z ≠ j) {b : ℝ}
    (h : b ≤ 1000 * ‖Y i - Y z‖ ∨ b ≤ 1000 * ‖Y j - Y z‖) :
    (562 ≤ 1000 * ‖Y i - Y z‖ ∧ b ≤ 1000 * ‖Y j - Y z‖) ∨ (562 ≤ 1000 * ‖Y j - Y z‖ ∧ b ≤ 1000 * ‖Y i - Y z‖) := by
  have s1 := L.sep i z zi.symm
  have s2 := L.sep j z zj.symm
  rcases h with h | h
  · exact Or.inr ⟨by linarith, h⟩
  · exact Or.inl ⟨by linarith, h⟩

theorem Lone.nine {d0 d1 : ℝ} (L : Lone Y i j d0 d1) {z : Label} (zi : z ≠ i) (zj : z ≠ j) :
    900 ≤ 1000 * ‖Y i - Y z‖ ∨ 900 ≤ 1000 * ‖Y j - Y z‖ := (L.no z zi zj).imp (fun h => by linarith) (fun h => by linarith)
end

theorem no_gap0 {Y : Config} {i j : Label} (L : Lone Y i j 0.876 0.900) : U < energy Y := by
  have hp := ser_le L.min.1
  rw [← pv_eq gap0_p] at hp
  have t := L.inner (by norm_num)
  norm_num at t
  refine pair_excluded gap0_scal gap0_free (by decide) L.min hp L.ij (by linarith) ?_ ?_ fun z zi zj => ?_
  · simp only [gap0]; push_cast; linarith
  · simp only [gap0]; push_cast; linarith
  · have := L.region zi zj (L.nine zi zj)
    simp only [gap0G]; push_cast at this ⊢; exact this

theorem no_gap1 {Y : Config} {i j : Label} (L : Lone Y i j 0.900 0.955) : U < energy Y := by
  have hp := ser_le L.min.1
  rw [← pv_eq gap1_p] at hp
  have t := L.inner (by norm_num)
  norm_num at t
  refine pair_excluded gap1_scal gap1_free (by decide) L.min hp L.ij (by linarith) ?_ ?_ fun z zi zj => ?_
  · simp only [gap1]; push_cast; linarith
  · simp only [gap1]; push_cast; linarith
  · have := L.region zi zj (L.nine zi zj)
    simp only [gap1G]; push_cast at this ⊢; exact this

theorem no_gap2 {Y : Config} {i j : Label} (L : Lone Y i j 0.955 0.990) : U < energy Y := by
  have hp := ser_le L.min.1
  rw [← pv_eq gap2_p] at hp
  have t := L.inner (by norm_num)
  norm_num at t
  refine pair_excluded gap2_scal gap2_free (by decide) L.min hp L.ij (by linarith) ?_ ?_ fun z zi zj => ?_
  · simp only [gap2]; push_cast; linarith
  · simp only [gap2]; push_cast; linarith
  · have := L.region zi zj (L.nine zi zj)
    simp only [gap2G]; push_cast at this ⊢; exact this

theorem no_gap3 {Y : Config} {i j : Label} (L : Lone Y i j 0.990 1.030) : U < energy Y := by
  have hp := ser_le L.min.1
  rw [← pv_eq gap3_p] at hp
  have t := L.inner (by norm_num)
  norm_num at t
  refine pair_excluded gap3_scal gap3_free (by decide) L.min hp L.ij (by linarith) ?_ ?_ fun z zi zj => ?_
  · simp only [gap3]; push_cast; linarith
  · simp only [gap3]; push_cast; linarith
  · have := L.region zi zj (L.nine zi zj)
    simp only [gap3G]; push_cast at this ⊢; exact this

theorem no_gap4 {Y : Config} {i j : Label} (L : Lone Y i j 1.030 1.085) : U < energy Y := by
  have hp := ser_le L.min.1
  rw [← pv_eq gap4_p] at hp
  have t := L.inner (by norm_num)
  norm_num at t
  have ta : (gap4.a : ℝ) ≤ gap4.Dt * ⟪Y i, Y j⟫ := by simp only [gap4]; push_cast; linarith
  have tb : gap4.Dt * ⟪Y i, Y j⟫ ≤ (gap4.b : ℝ) := by simp only [gap4]; push_cast; linarith
  obtain ⟨n, hn, ni, nj⟩ := L.normal
  obtain ⟨z, z', zz, zi, zj, zi', zj', far⟩ := L.two gap4_corners (by norm_num) (by norm_num) (by norm_num) (by norm_num [last]) hn ni nj
  refine pair_three gap4_scal gap4_kap L.min hp L.ij (by linarith) ta tb zz zi zj zi' zj' ?_ ?_ ?_
  · intro w wi wj wz wz'
    refine frv_ge gap4_scal gap4_free_0 (by decide) L.min.1 wi wj ta tb ?_
    have := L.region wi wj ((far w wi wj wz wz').imp le_of_lt le_of_lt)
    simp only [gap4G0]; push_cast at this ⊢; exact this
  · refine frv_ge gap4_scal gap4_free_1 (by decide) L.min.1 zi zj ta tb ?_
    have := L.region zi zj (L.nine zi zj)
    simp only [gap4G1]; push_cast at this ⊢; exact this
  · refine frv_ge gap4_scal gap4_free_1 (by decide) L.min.1 zi' zj' ta tb ?_
    have := L.region zi' zj' (L.nine zi' zj')
    simp only [gap4G1]; push_cast at this ⊢; exact this

theorem no_gap5 {Y : Config} {i j : Label} (L : Lone Y i j 1.085 1.120) : U < energy Y := by
  have hp := ser_le L.min.1
  rw [← pv_eq gap5_p] at hp
  have t := L.inner (by norm_num)
  norm_num at t
  have ta : (gap5.a : ℝ) ≤ gap5.Dt * ⟪Y i, Y j⟫ := by simp only [gap5]; push_cast; linarith
  have tb : gap5.Dt * ⟪Y i, Y j⟫ ≤ (gap5.b : ℝ) := by simp only [gap5]; push_cast; linarith
  obtain ⟨n, hn, ni, nj⟩ := L.normal
  obtain ⟨z, z', zz, zi, zj, zi', zj', far⟩ := L.two gap5_corners (by norm_num) (by norm_num) (by norm_num) (by norm_num [last]) hn ni nj
  refine pair_three gap5_scal gap5_kap L.min hp L.ij (by linarith) ta tb zz zi zj zi' zj' ?_ ?_ ?_
  · intro w wi wj wz wz'
    refine frv_ge gap5_scal gap5_free_0 (by decide) L.min.1 wi wj ta tb ?_
    have := L.region wi wj ((far w wi wj wz wz').imp le_of_lt le_of_lt)
    simp only [gap5G0]; push_cast at this ⊢; exact this
  · refine frv_ge gap5_scal gap5_free_1 (by decide) L.min.1 zi zj ta tb ?_
    have := L.region zi zj (L.nine zi zj)
    simp only [gap5G1]; push_cast at this ⊢; exact this
  · refine frv_ge gap5_scal gap5_free_1 (by decide) L.min.1 zi' zj' ta tb ?_
    have := L.region zi' zj' (L.nine zi' zj')
    simp only [gap5G1]; push_cast at this ⊢; exact this

theorem s09 (h7 : S07) : S09 := by
  intro Y hY i j hl hu
  obtain ⟨hU, sep⟩ := h7 Y hY
  have hij : i ≠ j := by
    rintro rfl
    simp only [chord, sub_self, norm_zero] at hl
    norm_num at hl
  by_contra no
  rw [not_nonempty_iff_eq_empty] at no
  simp only [chord] at hl hu sep
  have far : ∀ z, z ≠ i → z ≠ j → 0.9 < ‖Y i - Y z‖ ∨ 0.9 < ‖Y j - Y z‖ := by
    intro z zi zj
    by_contra c
    push Not at c
    have : z ∈ common Y i j := by
      classical
      unfold common
      exact mem_filter.mpr ⟨mem_univ _, ⟨zi.symm, c.1⟩, zj.symm, c.2⟩
    rw [no] at this
    simp at this
  have L : ∀ d0 d1, d0 ≤ ‖Y i - Y j‖ → ‖Y i - Y j‖ ≤ d1 → Lone Y i j d0 d1 := fun d0 d1 a b => ⟨hY, hij, sep, far, a, b⟩
  have c : ¬U < energy Y := not_lt.mpr hU.le
  rcases le_total ‖Y i - Y j‖ 0.900 with u | u
  · exact c (no_gap0 (L _ _ hl u))
  rcases le_total ‖Y i - Y j‖ 0.955 with u' | u'
  · exact c (no_gap1 (L _ _ u u'))
  rcases le_total ‖Y i - Y j‖ 0.990 with u2 | u2
  · exact c (no_gap2 (L _ _ u' u2))
  rcases le_total ‖Y i - Y j‖ 1.030 with u3 | u3
  · exact c (no_gap3 (L _ _ u2 u3))
  rcases le_total ‖Y i - Y j‖ 1.085 with u4 | u4
  · exact c (no_gap4 (L _ _ u3 u4))
  · exact c (no_gap5 (L _ _ u4 hu))

end T28.Two
