import T28.OnePieceE
import Mathlib.Combinatorics.Colex

/-! # The faces of a hull and the hypotheses of the one-hull inequality -/
noncomputable section
namespace T28.One
open Finset T28.Face T28.Face.K T28.One.K CaseGeometry

theorem lb27_val (i : Label) : lb27 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
theorem val_lb27 {n : ℕ} (h : n < 28) : (lb27 n).val = n := Nat.mod_eq_of_lt h
theorem bd_anti {k k' : ℕ} (h : k ≤ k') : bd k' ≤ bd k := by
  have h : (k : ℝ) ≤ k' := by exact_mod_cast h
  have : (9223372036854775808 - (k' : ℝ)) / 2 ^ 50 ≤ (9223372036854775808 - k) / 2 ^ 50 := div_le_div_of_nonneg_right (by linarith) (by positivity)
  unfold bd; linarith

/-- the number of a set of labels -/
def cd (τ : Equiv.Perm Label) (s : Finset Label) : ℕ := ∑ v ∈ s, 2 ^ (τ v).val
theorem cd_inj (τ : Equiv.Perm Label) : Function.Injective (cd τ) := by
  intro s t h
  have inj : Function.Injective fun v : Label => (τ v).val := fun a b h => τ.injective (Fin.ext h)
  have e : ∀ s : Finset Label, cd τ s = ∑ i ∈ s.image (fun v => (τ v).val), 2 ^ i := fun s => (sum_image (fun a _ b _ h => inj h)).symm
  rw [e, e] at h
  exact image_injective inj (geomSum_injective (n := 2) le_rfl h)
theorem cd_three (τ : Equiv.Perm Label) {a b c : Label} (h : a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    cd τ {a, b, c} = 2 ^ (τ a).val + (2 ^ (τ b).val + 2 ^ (τ c).val) := by
  unfold cd; rw [sum_insert (by simp [h.1, h.2.1]), sum_pair h.2.2]

/-- the corners of face `i` -/
def fx (R : RW) (i : ℕ) : Label := lb27 (R.fs.getD i f00).x
def fy (R : RW) (i : ℕ) : Label := lb27 (R.fs.getD i f00).y
def fz (R : RW) (i : ℕ) : Label := lb27 (R.fs.getD i f00).z
def Tt (R : RW) (τ : Equiv.Perm Label) (i : ℕ) : Finset Label := {τ.symm (fx R i), τ.symm (fy R i), τ.symm (fz R i)}

section
variable {R : RW} {t : List ℕ} {P : PC} {w X : ℕ} {Y : Config} {A : Faceted Y} {τ : Equiv.Perm Label}

theorem mkCtx {σ : Equiv.Perm Label} (hw : w = 2 ^ 3904) (rf : RowF R) (pf : PcF R t P w X) (fit : Fits R A σ) (cl : Cells R P.st Y σ) :
    Ctx R t P w X A σ.symm := by
  have adj : ∀ x y, adjacent A.mask x y = ad R (σ.symm x) (σ.symm y) := fun x y => by
    have := fit (σ.symm x) (σ.symm y)
    rwa [σ.apply_symm_apply, σ.apply_symm_apply] at this
  have sy : ∀ i j : Label, ad R i j = ad R j i := fun i j => by rw [← fit i j, ← fit j i, A.mask_sym]
  refine ⟨hw, rf, pf, adj, fun y z e => ?_⟩
  have ne : σ.symm y ≠ σ.symm z := fun h => (((A.edge y z).mp e).1) (σ.symm.injective h)
  obtain ⟨k, a, b, -⟩ := edge_info rf sy ne ((adj y z).symm.trans e)
  have C := cl _ k
  change Cell _ Y (σ (lb27 (eg R (σ.symm y) (σ.symm z)).y)) (σ (lb27 (eg R (σ.symm y) (σ.symm z)).z)) at C
  rw [a, b, lb27_val, lb27_val] at C
  rcases le_total (σ.symm y) (σ.symm z) with l | l
  · rw [min_eq_left l, max_eq_right l, σ.apply_symm_apply, σ.apply_symm_apply] at C; exact C
  · rw [min_eq_right l, max_eq_left l, σ.apply_symm_apply, σ.apply_symm_apply] at C; exact C.symm

theorem Ctx.vals (c : Ctx R t P w X A τ) {i : ℕ} (hi : i < 52) :
    (fx R i).val = (R.fs.getD i f00).x ∧ (fy R i).val = (R.fs.getD i f00).y ∧ (fz R i).val = (R.fs.getD i f00).z := by
  obtain ⟨⟨a, b, d⟩, -⟩ := c.rf.ff i hi
  exact ⟨val_lb27 a, val_lb27 b, val_lb27 d⟩
/-- The corners of a face are different and joined by edges. -/
theorem Ctx.eds (c : Ctx R t P w X A τ) {i : ℕ} (hi : i < 52) :
    (τ.symm (fx R i) ≠ τ.symm (fy R i) ∧ τ.symm (fx R i) ≠ τ.symm (fz R i) ∧ τ.symm (fy R i) ≠ τ.symm (fz R i)) ∧
      A.Edge (τ.symm (fy R i)) (τ.symm (fz R i)) ∧ A.Edge (τ.symm (fx R i)) (τ.symm (fz R i)) ∧ A.Edge (τ.symm (fx R i)) (τ.symm (fy R i)) := by
  obtain ⟨v1, v2, v3⟩ := c.vals hi
  obtain ⟨-, ⟨n1, n2, n3⟩, ⟨g1, g2, g3⟩, -⟩ := c.rf.ff i hi
  have E : ∀ {a b : Label}, ad R a b = true → A.Edge (τ.symm a) (τ.symm b) := fun {a b} h => by
    show adjacent A.mask _ _ = true
    rw [c.adj, τ.apply_symm_apply, τ.apply_symm_apply]; exact h
  have N : ∀ {a b : Label}, a.val ≠ b.val → τ.symm a ≠ τ.symm b := fun {a b} h e => h (congrArg Fin.val (τ.symm.injective e))
  exact ⟨⟨N (by rw [v1, v2]; exact n1), N (by rw [v1, v3]; exact n2), N (by rw [v2, v3]; exact n3)⟩,
    E (by rw [v2, v3]; exact g3), E (by rw [v1, v3]; exact g2), E (by rw [v1, v2]; exact g1)⟩
theorem Ctx.tile (c : Ctx R t P w X A τ) (h15 : S15) (hY : minimizes Y) {i : ℕ} (hi : i < 52) : Tt R τ i ∈ A.tiles := by
  obtain ⟨⟨n1, n2, n3⟩, e1, e2, e3⟩ := c.eds hi
  exact h15 Y hY A (triangle_in_faces A.mask_sym ⟨n1, n3, n2.symm, e3, e1, (A.mask_sym ..).trans e2⟩)
theorem Ctx.cd_Tt (c : Ctx R t P w X A τ) {i : ℕ} (hi : i < 52) : cd τ (Tt R τ i) = cod (R.fs.getD i f00) := by
  obtain ⟨v1, v2, v3⟩ := c.vals hi
  unfold Tt
  rw [cd_three τ (c.eds hi).1, τ.apply_symm_apply, τ.apply_symm_apply, τ.apply_symm_apply, v1, v2, v3]
  rfl
theorem Ctx.Tt_inj (c : Ctx R t P w X A τ) {i j : ℕ} (hi : i < 52) (hj : j < 52) (h : Tt R τ i = Tt R τ j) : i = j :=
  c.rf.dd i hi j hj (by rw [← c.cd_Tt hi, ← c.cd_Tt hj, h])
theorem Ctx.cover (c : Ctx R t P w X A τ) {s : Finset Label} (hs : s ∈ A.tiles) : ∃ i < 52, Tt R τ i = s := by
  obtain ⟨a, b, d, -, -, -, rfl⟩ := card_eq_three.mp (A.tile_card hs)
  obtain ⟨n1, n2, n3⟩ := tile_ne A hs
  have tr := A.tile_triangle n1 n2 n3 hs
  have e : A.Edge b d := tr.2.2.2.2.1
  obtain ⟨k, y, z, I⟩ := c.info e
  have ia := I a tr.2.2.2.1 ((A.mask_sym ..).trans tr.2.2.2.2.2)
  obtain ⟨-, f, f'⟩ := c.rf.ee _ k
  have key : ∀ x0, (τ a).val = x0 → (∃ i < 52, cod (R.fs.getD i f00) = cod ⟨x0, (eg R (τ b) (τ d)).y, (eg R (τ b) (τ d)).z, 0, 0, 0⟩) →
      ∃ i < 52, Tt R τ i = {a, b, d} := by
    rintro _ rfl ⟨i, hi, h⟩
    refine ⟨i, hi, cd_inj τ ?_⟩
    rw [c.cd_Tt hi, cd_three τ ⟨n1, n2, n3⟩, h]
    change 2 ^ (τ a).val + (2 ^ (eg R (τ b) (τ d)).y + 2 ^ (eg R (τ b) (τ d)).z) = _
    rw [y, z]
    rcases le_total (τ b) (τ d) with l | l
    · rw [min_eq_left l, max_eq_right l]
    · rw [min_eq_right l, max_eq_left l, Nat.add_comm (2 ^ (τ d).val)]
  exact ia.elim (fun h => key _ h f) (fun h => key _ h f')

/-! ### Cells and places -/
theorem Ctx.short (c : Ctx R t P w X A τ) {y z : Label} (e : A.Edge y z) (h : noL (sta P.st (ixx R (τ y) (τ z))) = true) : chord Y y z ≤ 0.9 := by
  rcases c.cell y z e with ⟨g, -⟩ | ⟨-, g, -⟩
  · exact g
  · exact absurd g (not_lt.mpr (noL_t h))
theorem Ctx.isS (c : Ctx R t P w X A τ) {y z : Label} (e : A.Edge y z) (h : chord Y y z ≤ 0.9) : noS (sta P.st (ixx R (τ y) (τ z))) = false := by
  rcases c.cell y z e with ⟨-, g, -⟩ | ⟨g, -⟩
  · exact noS_f g
  · exact absurd h (not_le.mpr g)
theorem Ctx.isL (c : Ctx R t P w X A τ) {y z : Label} (e : A.Edge y z) (h : 0.9 < chord Y y z) : noL (sta P.st (ixx R (τ y) (τ z))) = false := by
  rcases c.cell y z e with ⟨g, -⟩ | ⟨-, g, -⟩
  · exact absurd h (not_lt.mpr g)
  · exact noL_f g
theorem plc_ix {i j : Label} {x m : ℕ} (h : Plc R.es x i.val j.val m) : ixx R i j = m / 2 := by
  have q := mm_pair (i := i) (j := j) (.inl ⟨rfl, rfl⟩)
  unfold ixx; rw [q.1, q.2]; exact h.1
theorem Ctx.place (c : Ctx R t P w X A τ) {x y z : Label} (e : A.Edge y z) {m : ℕ} (h : Plc R.es (τ x).val (τ y).val (τ z).val m) :
    blk w X (2 * ixx R (τ y) (τ z) + if (τ x).val = (eg R (τ y) (τ z)).x then 0 else 1) = blk w X m := by
  have k := plc_ix h
  have ne : (eg R (τ y) (τ z)).x ≠ (eg R (τ y) (τ z)).x' := (c.rf.ee _ (c.info e).1).1
  have h2 := h.2
  have E : R.es.getD (m / 2) e00 = eg R (τ y) (τ z) := by unfold eg; rw [k]
  rw [E] at h2
  congr 1
  rcases Nat.mod_two_eq_zero_or_one m with q | q
  · rw [q, if_pos rfl] at h2
    rw [if_pos h2, k]; omega
  · rw [q, if_neg (by norm_num)] at h2
    rw [if_neg (by rw [h2]; exact ne.symm), k]; omega

theorem Ctx.checked (c : Ctx R t P w X A τ) {f : Finset Label → ℝ} {i : ℕ} (hi : i < 52) (hf : f (Tt R τ i) = bd (kk R P i)) :
    (mkC R P w X τ f).Checked Y (τ.symm (fx R i)) (τ.symm (fy R i)) (τ.symm (fz R i)) := by
  obtain ⟨v1, v2, v3⟩ := c.vals hi
  obtain ⟨-, -, -, p1, p2, p3⟩ := c.rf.ff i hi
  obtain ⟨-, e1, e2, e3⟩ := c.eds hi
  have T := fun a : Label => τ.apply_symm_apply a
  have q1 : Plc R.es (τ (τ.symm (fx R i))).val (τ (τ.symm (fy R i))).val (τ (τ.symm (fz R i))).val (R.fs.getD i f00).ex := by
    rw [T, T, T, v1, v2, v3]; exact p1
  have q2 : Plc R.es (τ (τ.symm (fy R i))).val (τ (τ.symm (fx R i))).val (τ (τ.symm (fz R i))).val (R.fs.getD i f00).ey := by
    rw [T, T, T, v1, v2, v3]; exact p2
  have q3 : Plc R.es (τ (τ.symm (fz R i))).val (τ (τ.symm (fx R i))).val (τ (τ.symm (fy R i))).val (R.fs.getD i f00).ez := by
    rw [T, T, T, v1, v2, v3]; exact p3
  have fit : ∀ k, (mkC R P w X τ f).Fits (fa w X P.d (R.fs.getD i f00) k) (τ.symm (fx R i)) (τ.symm (fy R i)) (τ.symm (fz R i)) := fun k =>
    ⟨by show fld P.d (R.fs.getD i f00).x = fld P.d (τ (τ.symm (fx R i))).val; rw [T, v1],
      by show fld P.d (R.fs.getD i f00).y = fld P.d (τ (τ.symm (fy R i))).val; rw [T, v2],
      by show fld P.d (R.fs.getD i f00).z = fld P.d (τ (τ.symm (fz R i))).val; rw [T, v3],
      (c.place e1 q1).symm, (c.place e2 q2).symm, (c.place e3 q3).symm⟩
  obtain ⟨s2, s3⟩ := c.pf.sh i hi
  have c2 := c.short e2 (by rw [plc_ix q2]; exact s2)
  have c3 := c.short e3 (by rw [plc_ix q3]; exact s3)
  rcases le_or_gt (chord Y (τ.symm (fy R i)) (τ.symm (fz R i))) 0.9 with h | h
  · have n := c.isS e1 h
    rw [plc_ix q1] at n
    refine .S _ (c.pf.faS i hi n) (fit _) ?_ h c2 c3
    show f (Tt R τ i) ≤ bd (P.kS.getD i 0)
    rw [hf]; exact bd_anti (kmx_S n)
  · have n := c.isL e1 h
    rw [plc_ix q1] at n
    refine .M _ (c.pf.faL i hi n) (fit _) ?_ h c2 c3
    show f (Tt R τ i) ≤ bd (P.kM.getD i 0)
    rw [hf]; exact bd_anti (kmx_L n)

/-! ### The hypotheses of the one-hull inequality -/
theorem Ctx.ok (c : Ctx R t P w X A τ) (h07 : S07) (h15 : S15) (h19 : S19) (hY : minimizes Y) {f : Finset Label → ℝ}
    (hf : ∀ i < 52, f (Tt R τ i) = bd (kk R P i)) :
    (mkC R P w X τ f).OKM leg2 Y A (fun y z i => live (sta P.st (ixx R (τ y) (τ z))) (21 + i)) (fun y z i => live (sta P.st (ixx R (τ y) (τ z))) i) where
  lam := c.pf.lam
  Xs x y z := by
    show blk w X (2 * ixx R (τ y) (τ z) + if (τ x).val = (eg R (τ y) (τ z)).x then 0 else 1) =
      blk w X (2 * ixx R (τ z) (τ y) + if (τ x).val = (eg R (τ z) (τ y)).x then 0 else 1)
    rw [ixx_comm R (τ z), eg_comm R (τ z)]
  Hs y z := Hs_symm ..
  Bs y z := by
    constructor
    · show lsB 40 (bS P.p (la (P.h.getD (max (τ y) (τ z)).val 0) (min (τ y) (τ z)).val) (lb (P.h.getD (max (τ y) (τ z)).val 0) (min (τ y) (τ z)).val)) =
        lsB 40 (bS P.p (la (P.h.getD (max (τ z) (τ y)).val 0) (min (τ z) (τ y)).val) (lb (P.h.getD (max (τ z) (τ y)).val 0) (min (τ z) (τ y)).val))
      rw [max_comm (τ z), min_comm (τ z)]
    · show lsB 21 (bL P.p (la (P.h.getD (max (τ y) (τ z)).val 0) (min (τ y) (τ z)).val) (lb (P.h.getD (max (τ y) (τ z)).val 0) (min (τ y) (τ z)).val)) =
        lsB 21 (bL P.p (la (P.h.getD (max (τ z) (τ y)).val 0) (min (τ z) (τ y)).val) (lb (P.h.getD (max (τ z) (τ y)).val 0) (min (τ z) (τ y)).val))
      rw [max_comm (τ z), min_comm (τ z)]
  loc y z e := ⟨Ctx.locS h07 h15 h19 hY c e, Ctx.locL h07 h15 h19 hY c e⟩
  side y z e := by
    refine ⟨fun i hi _ l1 => ?_, fun i hi l0 _ => ?_⟩
    · obtain ⟨g, G⟩ := ((c.ed e).S (noS_f (by have := l1.2; omega))).1
      exact sdS_sound (la_len ..) (lb_len ..) c.pf.fS G hi
    · obtain ⟨g, G⟩ := ((c.ed e).L (noL_f (by have := l0.1; omega))).1
      exact sdL_sound (la_len ..) (lb_len ..) c.pf.fL G hi
  oppS y z x x' xx t1 t2 h := by
    obtain ⟨e, q⟩ := c.two xx t1 t2
    have O := opp_sound (la_len ..) (lb_len ..) ((c.pf.op _ (c.info e).1).1 (c.isS e h))
    have m := mm_pair q
    show Outer leg2 (pS P.p) (hl (la (P.h.getD (max (τ x) (τ x')).val 0) (min (τ x) (τ x')).val) (lb (P.h.getD (max (τ x) (τ x')).val 0) (min (τ x) (τ x')).val))
    rw [m.1, m.2]; exact O
  oppL y z x x' xx t1 t2 h := by
    obtain ⟨e, q⟩ := c.two xx t1 t2
    have O := opp_sound (la_len ..) (lb_len ..) ((c.pf.op _ (c.info e).1).2 (c.isL e h))
    have m := mm_pair q
    show Outer leg2 (pL P.p) (hl (la (P.h.getD (max (τ x) (τ x')).val 0) (min (τ x) (τ x')).val) (lb (P.h.getD (max (τ x) (τ x')).val 0) (min (τ x) (τ x')).val))
    rw [m.1, m.2]; exact O
  far x x' xx ne h := by
    have nad : ad R (τ x) (τ x') = false := by rw [← c.adj]; exact Bool.eq_false_iff.mpr ne
    have u := hY.1.2
    have b2 : chord Y x x' ≤ 2 := (norm_sub_le _ _).trans (by rw [u, u]; norm_num)
    have pr : product Y x x' = 1 - chord Y x x' ^ 2 / 2 := by
      have := chord_sq u x x'
      change chord Y x x' ^ 2 = 2 - 2 * product Y x x' at this
      linarith
    have F : farOK ot (la (P.h.getD (max (τ x) (τ x')).val 0) (min (τ x) (τ x')).val) (lb (P.h.getD (max (τ x) (τ x')).val 0) (min (τ x) (τ x')).val) = true := by
      rcases lt_or_gt_of_ne (fun h => xx (τ.injective h) : τ x ≠ τ x') with l | l
      · rw [max_eq_right l.le, min_eq_left l.le]; exact c.pf.far _ (τ x').isLt _ l (by rw [c.sy]; exact nad)
      · rw [max_eq_left l.le, min_eq_right l.le]; exact c.pf.far _ (τ x).isLt _ l nad
    show ser leg2 (hl _ _) (product Y x x') ≤ _
    rw [pr]; exact far_sound (la_len ..) (lb_len ..) F ⟨h, b2⟩
  edge y z x x' xx t1 t2 := by
    obtain ⟨e, q⟩ := c.two xx t1 t2
    have D := c.ed e
    have ne : (eg R (τ y) (τ z)).x ≠ (eg R (τ y) (τ z)).x' := (c.rf.ee _ (c.info e).1).1
    have XX : ∀ a, lane ((mkC R P w X τ f).X x y z) a + lane ((mkC R P w X τ f).X x' y z) a =
        lane (blk w X (2 * ixx R (τ y) (τ z))) a + lane (blk w X (2 * ixx R (τ y) (τ z) + 1)) a := by
      intro a
      show lane (blk w X (2 * ixx R (τ y) (τ z) + if (τ x).val = (eg R (τ y) (τ z)).x then 0 else 1)) a +
        lane (blk w X (2 * ixx R (τ y) (τ z) + if (τ x').val = (eg R (τ y) (τ z)).x then 0 else 1)) a = _
      rcases q with ⟨h, h'⟩ | ⟨h, h'⟩
      · rw [if_pos h, if_neg (by rw [h']; exact ne.symm)]; rfl
      · rw [if_neg (by rw [h]; exact ne.symm), if_pos h', Nat.add_comm]; rfl
    refine ⟨fun h a ha l => ?_, fun h a ha l => ?_⟩
    · rw [XX]
      show _ ≤ 2 * (lsB 40 _).getD a 0
      rw [lsB_get ha]; exact (D.S (c.isS e h)).2 a ha l
    · rw [XX]
      show _ ≤ 2 * (lsB 21 _).getD a 0
      rw [lsB_get ha]; exact (D.L (c.isL e h)).2 a ha l
  face s hs := by
    obtain ⟨i, hi, rfl⟩ := c.cover hs
    exact ⟨_, _, _, rfl, c.checked hi (hf i hi)⟩
end
end T28.One
#print axioms T28.One.Ctx.ok
#print axioms T28.One.mkCtx
