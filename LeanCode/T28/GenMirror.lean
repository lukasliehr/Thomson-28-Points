import T28.GenNineTab

/-! # The mirror image of a hull, and the final statement about one hull

The hulls of the list `A` (T28/GenRestA.lean) are written with the other orientation than the hulls of the searches. -/
noncomputable section
namespace T28.Gen
open T28.Cls Finset T28.Hull27 T28.Hull27.Atlas CaseGeometry

/-! ## The check -/
/-- a face with its last two corners exchanged -/
def twist (g : ℕ) : ℕ := Nat.add (Nat.land g 255) (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight g 8) 255) 16) (Nat.shiftLeft (Nat.shiftRight g 16) 8))
def hasAt (F t i : ℕ) : Bool := and (Nat.beq (Nat.land (Nat.shiftRight F (Nat.mul 24 i)) 16777215) t) (Nat.blt i 53)
/-- the face `t` is a face of `F` near the place `j` -/
def near1 (F t j n : ℕ) : Bool := Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ ih d => or (hasAt F t (Nat.add j d)) (or (and (Nat.blt d j) (hasAt F t (Nat.sub j d))) (ih (Nat.add d 1)))) n 0
def mir1 (G G' : ℕ) : Bool := Nat.rec (motive := fun _ => Bool) true (fun j ih =>
  and (force (twist (Nat.land (Nat.shiftRight G' (Nat.mul 24 (Nat.add j 1))) 16777215)) fun t => near1 G t (Nat.add j 1) 8) ih) 52
/-- every face of `F'` is the mirror image of a face of `F`. The face `i` of `F` has the place `i + 1`; the lowest 24 bits are the number `k`, so that the
numbers of different hulls differ in their lowest bits (the kernel looks at these first). -/
def mirr (F F' k : ℕ) : Bool := and (Nat.blt k 16777216) (force (Nat.add (Nat.shiftLeft F 24) k) fun G => force (Nat.add (Nat.shiftLeft F' 24) k) fun G' => mir1 G G')
/-- the hulls `0, ..., m - 1` of `HH` are the mirror images of the hulls `off, ...` of `HL` -/
def mirL (HL HH off m : ℕ) : Bool := Nat.rec (motive := fun _ => Bool) true (fun k ih =>
  and (force (hullAt HH k) fun F => force (hullAt HL (Nat.add off k)) fun F' => mirr F F' k) ih) m

theorem frc (e : ℕ) (f : ℕ → Bool) : force e f = f e := rfl

theorem face_num (F i : ℕ) : Nat.land (Nat.shiftRight F (Nat.mul 24 i)) 16777215 = F / 2 ^ (24 * i) % 2 ^ 24 := by
  rw [show Nat.shiftRight F (Nat.mul 24 i) = F / 2 ^ (24 * i) from Nat.shiftRight_eq_div_pow _ _]
  show F / 2 ^ (24 * i) &&& 16777215 = _
  rw [show (16777215 : ℕ) = 2 ^ 24 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
theorem byt_eq (F k : ℕ) : byt F k = F / 2 ^ (8 * k) % 256 := by unfold byt; first | rfl | (rw [pow_mul]; norm_num)
theorem byt_face (F i r : ℕ) : byt F (3 * i + r) = F / 2 ^ (24 * i) / 2 ^ (8 * r) % 256 := by
  rw [byt_eq, Nat.div_div_eq_div_mul, ← pow_add]; congr 3; ring

theorem hasAt_ok {F F' i j : ℕ} (h : hasAt F (twist (Nat.land (Nat.shiftRight F' (Nat.mul 24 j)) 16777215)) i = true) :
    i < 53 ∧ fv F (3 * i) = fv F' (3 * j) ∧ fv F (3 * i + 1) = fv F' (3 * j + 2) ∧ fv F (3 * i + 2) = fv F' (3 * j + 1) := by
  obtain ⟨h1, h2⟩ := and_iff.mp h
  refine ⟨Nat.le_of_ble_eq_true h2, ?_⟩
  have h1 := Nat.eq_of_beq_eq_true h1
  rw [face_num, face_num] at h1
  have b0 := byt_face F i 0; have b1 := byt_face F i 1; have b2 := byt_face F i 2
  have c0 := byt_face F' j 0; have c1 := byt_face F' j 1; have c2 := byt_face F' j 2
  generalize F / 2 ^ (24 * i) = X at *
  generalize F' / 2 ^ (24 * j) = Y at *
  have tw : ∀ g, twist g = g % 256 + ((g / 256 % 256) * 65536 + (g / 65536) * 256) := fun g => by
    show (g &&& 255) + (((g >>> 8) &&& 255) <<< 16 + (g >>> 16) <<< 8) = _
    rw [show (255 : ℕ) = 2 ^ 8 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  rw [tw] at h1
  norm_num at b0 b1 b2 c0 c1 c2 h1
  unfold fv
  rw [b0, b1, b2, c0, c1, c2]
  have dec : ∀ X : ℕ, X % 16777216 = X % 256 + 256 * (X / 256 % 256) + 65536 * (X / 65536 % 256) := fun X => by omega
  have u0 : Y % 16777216 % 256 = Y % 256 := by omega
  have u1 : Y % 16777216 / 256 % 256 = Y / 256 % 256 := by omega
  have u2 : Y % 16777216 / 65536 = Y / 65536 % 256 := by omega
  rw [u1, u2, dec X] at h1
  have l0 := Nat.mod_lt X (by norm_num : 0 < 256); have l1 := Nat.mod_lt (X / 256) (by norm_num : 0 < 256); have l2 := Nat.mod_lt (X / 65536) (by norm_num : 0 < 256)
  have m0 := Nat.mod_lt Y (by norm_num : 0 < 256); have m1 := Nat.mod_lt (Y / 256) (by norm_num : 0 < 256); have m2 := Nat.mod_lt (Y / 65536) (by norm_num : 0 < 256)
  generalize X % 256 = x0 at *; generalize X / 256 % 256 = x1 at *; generalize X / 65536 % 256 = x2 at *
  generalize Y % 256 = y0 at *; generalize Y / 256 % 256 = y1 at *; generalize Y / 65536 % 256 = y2 at *
  clear dec u0 u1 u2 b0 b1 b2 c0 c1 c2
  refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> omega

theorem near1_ok {F t j : ℕ} (n : ℕ) (h : near1 F t (Nat.add j 1) n = true) : ∃ i, 1 ≤ i ∧ hasAt F t i = true := by
  unfold near1 at h
  generalize 0 = d at h
  induction n generalizing d with
  | zero => cases h
  | succ n ih =>
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · exact ⟨_, (by show 1 ≤ j + 1 + d; omega), h⟩
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · obtain ⟨h1, h2⟩ := and_iff.mp h
      have h1 : d < j + 1 := Nat.le_of_ble_eq_true h1
      exact ⟨_, (by show 1 ≤ j + 1 - d; omega), h2⟩
    · exact ih _ h

theorem salt {F k : ℕ} (hk : k < 16777216) (i r : ℕ) : fv (Nat.add (Nat.shiftLeft F 24) k) (3 * (i + 1) + r) = fv F (3 * i + r) := by
  unfold fv
  rw [byt_eq, byt_eq, show Nat.add (Nat.shiftLeft F 24) k = F * 2 ^ 24 + k by show F <<< 24 + k = _; rw [Nat.shiftLeft_eq],
    show 8 * (3 * (i + 1) + r) = 24 + 8 * (3 * i + r) by ring, pow_add, ← Nat.div_div_eq_div_mul]
  congr 3; omega
theorem mirr_ok {F F' k : ℕ} (h : mirr F F' k = true) : ∀ j < 52, ∃ i < 52, fv F (3 * i) = fv F' (3 * j) ∧ fv F (3 * i + 1) = fv F' (3 * j + 2) ∧ fv F (3 * i + 2) = fv F' (3 * j + 1) := by
  obtain ⟨hk, h⟩ := and_iff.mp h
  have hk : k < 16777216 := Nat.le_of_ble_eq_true hk
  have h : mir1 (Nat.add (Nat.shiftLeft F 24) k) (Nat.add (Nat.shiftLeft F' 24) k) = true := h
  have f0 := fun i => salt (F := F) hk i 0; have f1 := fun i => salt (F := F) hk i 1; have f2 := fun i => salt (F := F) hk i 2
  have g0 := fun i => salt (F := F') hk i 0; have g1 := fun i => salt (F := F') hk i 1; have g2 := fun i => salt (F := F') hk i 2
  simp only [add_zero] at f0 g0
  generalize Nat.add (Nat.shiftLeft F 24) k = G at *
  generalize Nat.add (Nat.shiftLeft F' 24) k = G' at *
  have key : ∀ n, (Nat.rec (motive := fun _ => Bool) true (fun j ih =>
      and (force (twist (Nat.land (Nat.shiftRight G' (Nat.mul 24 (Nat.add j 1))) 16777215)) fun t => near1 G t (Nat.add j 1) 8) ih) n : Bool) = true →
      ∀ j < n, ∃ i, 1 ≤ i ∧ hasAt G (twist (Nat.land (Nat.shiftRight G' (Nat.mul 24 (Nat.add j 1))) 16777215)) i = true := by
    intro n
    induction n with
    | zero => intro _ j hj; omega
    | succ n ih =>
      intro h j hj
      obtain ⟨h1, h2⟩ := and_iff.mp h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with l | rfl
      · exact ih h2 j l
      · exact near1_ok 8 h1
  intro j hj
  obtain ⟨i, i1, c⟩ := key 52 h j hj
  obtain ⟨hi, e0, e1, e2⟩ := hasAt_ok c
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' i1
  refine ⟨i, by omega, ?_, ?_, ?_⟩
  · rw [← f0, ← g0]; exact e0
  · rw [← f1, ← g2]; exact e1
  · rw [← f2, ← g1]; exact e2

theorem fit_mirr {T : Atlas} (r : T.Regular) {F F' k : ℕ} (m : mirr F F' k = true) (h : Fit T F) : Fit (flip T) F' := by
  obtain ⟨φ, inj, tri⟩ := h
  refine ⟨φ, inj, fun j hj => ?_⟩
  obtain ⟨i, hi, e0, e1, e2⟩ := mirr_ok m j hj
  have t := tri i hi
  rw [e0, e1, e2] at t
  exact tri_flip r t.rot.rot

/-! ## The final statement about one hull -/
/-- the hull `F` is a row of the list or impossible for a minimizer -/
def RowOr (FL : List ℕ) (F : ℕ) : Prop := (∃ r ∈ FL, ∃ l, rowChk F r l = true) ∨ NoHull F
/-- if a minimizer has the hull `F` or its mirror image, then its hull is a row of the list -/
def Ends (FL : List ℕ) (F : ℕ) : Prop := ∀ Y, minimizes Y → ∀ A : Faceted Y, (∀ v, (A.atlas.nbr v).card ≤ 7) → (Fit A.atlas F ∨ Fit (flip A.atlas) F) → ∃ r ∈ FL, IsRow A r

theorem RowOr.ends (h07 : Known) {FL : List ℕ} {F : ℕ} (h : RowOr FL F) : Ends FL F := fun Y hY A h7 fit => by
  obtain ⟨reg, pure, -⟩ := facts h07 hY A h7
  rcases h with ⟨r, hr, l, c⟩ | no
  · exact ⟨r, hr, isRow_of reg pure fit c⟩
  · exact absurd fit (no Y hY A h7)
theorem Ends.mirr (h07 : Known) {FL : List ℕ} {F F' k : ℕ} (m : mirr F F' k = true) (h : Ends FL F') : Ends FL F := fun Y hY A h7 fit => by
  obtain ⟨reg, pure, -⟩ := facts h07 hY A h7
  exact h Y hY A h7 (fit.elim (fun f => .inr (fit_mirr reg m f)) fun f => .inl (fit_mirr (flip_regular reg pure) m f))

theorem mirL_ok {HL HH off : ℕ} : ∀ {m : ℕ}, mirL HL HH off m = true → ∀ k < m, Gen.mirr (hullAt HH k) (hullAt HL (off + k)) k = true
  | 0, _, k, hk => by omega
  | m + 1, h, k, hk => by
    obtain ⟨h1, h2⟩ := and_iff.mp h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with l | rfl
    · exact mirL_ok h2 k l
    · exact h1

/-- a searched class whose hulls are the mirror images of the hulls `off, ...` of a list -/
theorem Among.mirror (h07 : Known) {FL : List ℕ} {HL nL : ℕ} (R : ∀ k < nL, RowOr FL (hullAt HL k)) {HH nH a b off : ℕ} (h : Among HH nH a b)
    (e : mirL HL HH off nH = true) (le : off + nH ≤ nL) : Done FL fun x y => x = a ∧ y = b := by
  rintro Y hY A h7 ⟨ha, hb⟩
  obtain ⟨k, hk, fit⟩ := h Y hY A h7 ha hb
  exact ((R (off + k) (by omega)).ends h07).mirr h07 (mirL_ok e k hk) Y hY A h7 fit
end T28.Gen
#print axioms T28.Gen.Among.mirror
