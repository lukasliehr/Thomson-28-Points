import T28.RefSym

/-! The symmetry group of the critical configuration: the images of the points 0, 1, 2, 16 determine a map, and their
inner products leave 12 possible images. -/

namespace T28.Ref
open Finset CAP CAP.Interval
open scoped RealInnerProductSpace
noncomputable section
variable {a b c d : ℝ}

/-- The enclosure of an inner product, with numerals as arguments. -/
def ballIP (i j : ℕ) : Ball :=
  frcN (ob i) fun o => frcN (ob j) fun q => frcN (tn2 i j) fun t => frcN (sg2 i j) fun s => (bdot ops envNear o q t s).v

theorem ballIP_sound (h : Critical a b c d) (i j : Fin 28) : FEnc pr bi (ballIP i j) ⟪conf a b c d i, conf a b c d j⟫ := by
  have H := fenc_inner h i j
  rw [ballIP, frcN_eq, frcN_eq, frcN_eq, frcN_eq]
  exact H

/-- The inner products of the pairs `i, j` and `k, l` differ. -/
def farP (i j k l : ℕ) : Bool :=
  (fun u : Ball => gtQ pr bi u 1 10000 || gtQ pr bi (negB bi u) 1 10000) (ops.sub (ballIP i j) (ballIP k l))

theorem farP_sound (h : Critical a b c d) {i j k l : Fin 28} (e : farP i j k l = true) :
    ⟪conf a b c d i, conf a b c d j⟫ ≠ ⟪conf a b c d k, conf a b c d l⟫ := by
  intro z
  have H := fsub_sound (ballIP_sound h i j) (ballIP_sound h k l)
  rw [z, sub_self] at H
  rw [farP, Bool.or_eq_true] at e
  rcases e with e | e
  · have := gtQ_sound (by norm_num) e H
    norm_num at this
  · have := gtQ_sound (by norm_num) e (negB_sound H)
    norm_num at this

set_option maxRecDepth 100000 in
theorem frame_complete : ∀ i j : Fin 28, i ≠ j → farP i j 0 1 = false →
    ∀ k : Fin 28, i ≠ k → j ≠ k → farP i k 0 2 = false → farP j k 1 2 = false →
    ∀ l : Fin 28, farP i l 0 16 = false → farP j l 1 16 = false → farP k l 2 16 = false →
    ∃ q : Key, perm q 0 = i ∧ perm q 1 = j ∧ perm q 2 = k ∧ perm q 16 = l := by decide +kernel

/-- The images of the points 0, 1, 2 determine a linear map. -/
theorem landmark_ext (p : P4) (R S : V ≃ₗᵢ[ℝ] V) (h0 : R (cf p 0) = S (cf p 0))
    (h1 : R (cf p 1) = S (cf p 1)) (h2 : R (cf p 2) = S (cf p 2)) : R = S := by
  have r0 := (rR_pos p (show 0 < 3 by norm_num)).ne'
  have p0 : cf p 0 = (!₂[rR p 0, rR p 0, rR p 0] : V) := ext3 (cf0 p 0) (cf0 p 1) (cf0 p 2)
  have p1 : cf p 1 = (!₂[rR p 0, -rR p 0, -rR p 0] : V) := by
    rw [conf_eq]
    refine ext3 ?_ ?_ ?_
    · show 1 * zR p 0 0 * rR p 0 = rR p 0; rw [z00]; ring
    · show -1 * zR p 0 1 * rR p 0 = -rR p 0; rw [z01]; ring
    · show -1 * zR p 0 2 * rR p 0 = -rR p 0; rw [z02]; ring
  have p2 : cf p 2 = (!₂[-rR p 0, rR p 0, -rR p 0] : V) := by
    rw [conf_eq]
    refine ext3 ?_ ?_ ?_
    · show -1 * zR p 0 0 * rR p 0 = -rR p 0; rw [z00]; ring
    · show 1 * zR p 0 1 * rR p 0 = rR p 0; rw [z01]; ring
    · show -1 * zR p 0 2 * rR p 0 = -rR p 0; rw [z02]; ring
  apply DFunLike.ext
  intro v
  have dec : v = ((v 0 + v 1) / (2 * rR p 0)) • cf p 0 + ((v 0 - v 2) / (2 * rR p 0)) • cf p 1 +
      ((v 1 - v 2) / (2 * rR p 0)) • cf p 2 := by
    rw [p0, p1, p2]
    apply ext3
    · show v 0 = (v 0 + v 1) / (2 * rR p 0) * rR p 0 + (v 0 - v 2) / (2 * rR p 0) * rR p 0 + (v 1 - v 2) / (2 * rR p 0) * -rR p 0
      field_simp; ring
    · show v 1 = (v 0 + v 1) / (2 * rR p 0) * rR p 0 + (v 0 - v 2) / (2 * rR p 0) * -rR p 0 + (v 1 - v 2) / (2 * rR p 0) * rR p 0
      field_simp; ring
    · show v 2 = (v 0 + v 1) / (2 * rR p 0) * rR p 0 + (v 0 - v 2) / (2 * rR p 0) * -rR p 0 + (v 1 - v 2) / (2 * rR p 0) * -rR p 0
      field_simp; ring
  rw [dec]
  simp only [map_add, map_smul, h0, h1, h2]

/-- Every symmetry of the critical configuration is one of the 12 maps. -/
theorem sym_classified (h : Critical a b c d) (R : V ≃ₗᵢ[ℝ] V)
    (hR : Set.range (R ∘ conf a b c d) = Set.range (conf a b c d)) : ∃ k, R = symMap k := by
  have hh (i : Fin 28) : ∃ l, R (conf a b c d i) = conf a b c d l := by
    have hm : R (conf a b c d i) ∈ Set.range (conf a b c d) := by rw [← hR]; exact ⟨i, rfl⟩
    obtain ⟨l, hl⟩ := hm
    exact ⟨l, hl.symm⟩
  choose σ hσ using hh
  have hs : Function.Injective σ := fun i j e =>
    h.admissible.1 (R.injective ((hσ i).trans ((congrArg (conf a b c d) e).trans (hσ j).symm)))
  have g (i j : Fin 28) : farP (σ i) (σ j) i j = false := by
    rw [← Bool.not_eq_true]
    refine fun e => farP_sound h e ?_
    rw [← hσ, ← hσ, R.inner_map_map]
  obtain ⟨q, q0, q1, q2, -⟩ := frame_complete (σ 0) (σ 1) (hs.ne (by decide)) (g 0 1) (σ 2) (hs.ne (by decide)) (hs.ne (by decide))
    (g 0 2) (g 1 2) (σ 16) (g 0 16) (g 1 16) (g 2 16)
  have A (i : Fin 28) : symMap q (conf a b c d i) = conf a b c d (perm q i) := act (P a b c d) q i
  exact ⟨q, landmark_ext (P a b c d) _ _ ((hσ 0).trans (by rw [← q0]; exact (A 0).symm))
    ((hσ 1).trans (by rw [← q1]; exact (A 1).symm)) ((hσ 2).trans (by rw [← q2]; exact (A 2).symm))⟩

theorem sym_preserves (p : P4) (k : Key) : Set.range (symMap k ∘ cf p) = Set.range (cf p) := by
  have e : symMap k ∘ cf p = cf p ∘ perm k := funext (act p k)
  rw [e]
  exact (Finite.injective_iff_surjective.mp (perm_inj k)).range_comp _

theorem _root_.T28.Critical.symmetries (h : Critical a b c d) (R : V ≃ₗᵢ[ℝ] V) :
    Set.range (R ∘ conf a b c d) = Set.range (conf a b c d) ↔ Symm12 R := by
  have signs (c : Bool) : sgn c = 1 ∨ sgn c = -1 := by cases c <;> simp [sgn]
  constructor
  · intro hR
    obtain ⟨k, rfl⟩ := sym_classified h R hR
    exact ⟨k.1, _, _, signs _, signs _, symMap_apply k⟩
  · rintro ⟨j, s, t, hs, ht, hR⟩
    have back (c : ℝ) (hc : c = 1 ∨ c = -1) : ∃ q, c = sgn q := by
      rcases hc with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    obtain ⟨q, rfl⟩ := back s hs
    obtain ⟨q', rfl⟩ := back t ht
    have e : R = symMap (j, q, q') := DFunLike.ext _ _ hR
    rw [e]; exact sym_preserves (P a b c d) _

end
end T28.Ref
