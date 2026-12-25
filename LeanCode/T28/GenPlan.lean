import T28.GenListA
import T28.EightDeg
import T28.GenKr05
import T28.GenKr50
import T28.GenKr24
import T28.GenKc04
import T28.GenKc14
import T28.GenKc40
import T28.GenKc41
import T28.GenKa42
import T28.GenKa43
import T28.GenC00
import T28.GenC01
import T28.GenC02
import T28.GenKm03a
import T28.GenC10
import T28.GenC11
import T28.GenC20
import T28.GenC21
import T28.GenC30
import T28.GenKm31b

/-! # The hull of a minimizer is the reference hull

`Rest` collects what is open: the classes without a certificate or search; `Left5`: five hulls of the list `A`. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace T28.Gen
open T28.Cls CaseGeometry

/-- the class with `a` vertices of degree 4 and `b` of degree 7 gives only rows of the list -/
def Class (FL : List ℕ) (a b : ℕ) : Prop := Done FL fun x y => x = a ∧ y = b

structure Rest (FL : List ℕ) : Prop where
  c12 : Class FL 1 2
  c13 : Class FL 1 3
  c22 : Class FL 2 2
  c23 : Class FL 2 3
  c32 : Class FL 3 2
  c33 : Class FL 3 3

abbrev Ref1 : List ℕ := [Ref.refRow]

theorem d_r05 (h07 : Known) : Done Ref1 fun x y => 0 ≤ x ∧ 5 ≤ y := done_of (GenKr05.shut h07)
theorem d_r50 (h07 : Known) : Done Ref1 fun x y => 5 ≤ x ∧ 0 ≤ y := done_of (GenKr50.shut h07)
theorem d_r24 (h07 : Known) : Done Ref1 fun x y => 2 ≤ x ∧ 4 ≤ y := done_of (GenKr24.shut h07)
theorem d_c04 (h07 : Known) : Done Ref1 fun x y => x = 0 ∧ y = 4 := done_of (GenKc04.shut h07)
theorem d_c14 (h07 : Known) : Done Ref1 fun x y => x = 1 ∧ y = 4 := done_of (GenKc14.shut h07)
theorem d_c40 (h07 : Known) : Done Ref1 fun x y => x = 4 ∧ y = 0 := done_of (GenKc40.shut h07)
theorem d_c41 (h07 : Known) : Done Ref1 fun x y => x = 4 ∧ y = 1 := done_of (GenKc41.shut h07)
theorem d_a42 (h07 : Known) : Done Ref1 fun x y => x = 4 ∧ y = 2 := done_of (GenKa42.shut h07)
theorem d_a43 (h07 : Known) : Done Ref1 fun x y => x = 4 ∧ y = 3 := done_of (GenKa43.shut h07)
theorem m_00 : mirL A.HL C00.HH 0 C00.nH = true := by decide +kernel
theorem d_00 (h07 : Known) (five : Left5) : Done Ref1 fun x y => x = 0 ∧ y = 0 := (C00.among h07).mirror h07 (listA h07 five) m_00 (by decide)
theorem m_01 : mirL A.HL C01.HH 434 C01.nH = true := by decide +kernel
theorem d_01 (h07 : Known) (five : Left5) : Done Ref1 fun x y => x = 0 ∧ y = 1 := (C01.among h07).mirror h07 (listA h07 five) m_01 (by decide)
theorem m_02 : mirL A.HL C02.HH 2110 C02.nH = true := by decide +kernel
theorem d_02 (h07 : Known) (five : Left5) : Done Ref1 fun x y => x = 0 ∧ y = 2 := (C02.among h07).mirror h07 (listA h07 five) m_02 (by decide)
theorem m_03 : mirL A.HL Cm03a.HH 0 Cm03a.nH = true := by decide +kernel
theorem d_03 (h07 : Known) (five : Left5) : Done Ref1 fun x y => x = 0 ∧ y = 3 := (GenKm03a.among h07).mirror h07 (listA h07 five) m_03 (by decide)
theorem m_10 : mirL A.HL C10.HH 227 C10.nH = true := by decide +kernel
theorem d_10 (h07 : Known) (five : Left5) : Done Ref1 fun x y => x = 1 ∧ y = 0 := (C10.among h07).mirror h07 (listA h07 five) m_10 (by decide)
theorem m_11 : mirL A.HL C11.HH 1198 C11.nH = true := by decide +kernel
theorem d_11 (h07 : Known) (five : Left5) : Done Ref1 fun x y => x = 1 ∧ y = 1 := (C11.among h07).mirror h07 (listA h07 five) m_11 (by decide)
theorem m_20 : mirL A.HL C20.HH 417 C20.nH = true := by decide +kernel
theorem d_20 (h07 : Known) (five : Left5) : Done Ref1 fun x y => x = 2 ∧ y = 0 := (C20.among h07).mirror h07 (listA h07 five) m_20 (by decide)
theorem m_21 : mirL A.HL C21.HH 2405 C21.nH = true := by decide +kernel
theorem d_21 (h07 : Known) (five : Left5) : Done Ref1 fun x y => x = 2 ∧ y = 1 := (C21.among h07).mirror h07 (listA h07 five) m_21 (by decide)
theorem m_30 : mirL A.HL C30.HH 0 C30.nH = true := by decide +kernel
theorem d_30 (h07 : Known) (five : Left5) : Done Ref1 fun x y => x = 3 ∧ y = 0 := (C30.among h07).mirror h07 (listA h07 five) m_30 (by decide)
theorem m_31 : mirL A.HL Cm31b.HH 2693 Cm31b.nH = true := by decide +kernel
theorem d_31 (h07 : Known) (five : Left5) : Done Ref1 fun x y => x = 3 ∧ y = 1 := (GenKm31b.among h07).mirror h07 (listA h07 five) m_31 (by decide)

def plan28 : List Reg := [⟨0, 5, true⟩, ⟨5, 0, true⟩, ⟨2, 4, true⟩, ⟨0, 4, false⟩, ⟨1, 4, false⟩, ⟨4, 0, false⟩, ⟨4, 1, false⟩, ⟨4, 2, false⟩, ⟨4, 3, false⟩, ⟨0, 0, false⟩, ⟨0, 1, false⟩, ⟨0, 2, false⟩, ⟨0, 3, false⟩, ⟨1, 0, false⟩, ⟨1, 1, false⟩, ⟨2, 0, false⟩, ⟨2, 1, false⟩, ⟨3, 0, false⟩, ⟨3, 1, false⟩, ⟨1, 2, false⟩, ⟨1, 3, false⟩, ⟨2, 2, false⟩, ⟨2, 3, false⟩, ⟨3, 2, false⟩, ⟨3, 3, false⟩]
theorem plan_ok : planOK plan28 = true := by decide +kernel

theorem all_rows (h07 : Known) (five : Left5) (R : Rest Ref1) : AllRows Ref1 := by
  refine plan h07 (T28.C8.sdeg h07) plan_ok fun r hr => ?_
  unfold plan28 at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact d_r05 h07
  · exact d_r50 h07
  · exact d_r24 h07
  · exact d_c04 h07
  · exact d_c14 h07
  · exact d_c40 h07
  · exact d_c41 h07
  · exact d_a42 h07
  · exact d_a43 h07
  · exact d_00 h07 five
  · exact d_01 h07 five
  · exact d_02 h07 five
  · exact d_03 h07 five
  · exact d_10 h07 five
  · exact d_11 h07 five
  · exact d_20 h07 five
  · exact d_21 h07 five
  · exact d_30 h07 five
  · exact d_31 h07 five
  · exact R.c12
  · exact R.c13
  · exact R.c22
  · exact R.c23
  · exact R.c32
  · exact R.c33

/-- **The hull of every minimizer is the reference hull**, up to the names of the points. -/
theorem hull (h07 : Known) (five : Left5) (R : Rest Ref1) : ∀ Y, minimizes Y → ∀ A : Faceted Y, IsRow A Ref.refRow := fun Y hY A => by
  obtain ⟨r, hr, h⟩ := all_rows h07 five R Y hY A
  rwa [List.mem_singleton.mp hr] at h
end T28.Gen
#print axioms T28.Gen.hull
