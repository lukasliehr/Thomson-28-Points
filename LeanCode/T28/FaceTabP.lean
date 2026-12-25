import T28.FaceLeg
import T28.FaceLong
import T28.FaceChkP

/-! # The tables of the functions of one variable for the Legendre polynomials -/
set_option Elab.async false
noncomputable section
namespace T28.Face
open Real CaseGeometry K

theorem legS : ∀ i < 40, rowOK (lrS (rowS.getD i r0)) = true := by
  intro i hi; interval_cases i
  exacts [pS_0, pS_1, pS_2, pS_3, pS_4, pS_5, pS_6, pS_7, pS_8, pS_9, pS_10, pS_11, pS_12, pS_13, pS_14, pS_15, pS_16, pS_17, pS_18, pS_19, pS_20, pS_21, pS_22, pS_23, pS_24, pS_25, pS_26, pS_27, pS_28, pS_29, pS_30, pS_31, pS_32, pS_33, pS_34, pS_35, pS_36, pS_37, pS_38, pS_39]
theorem intS : ∀ i, i + 1 < 40 → intOK (lrS (rowS.getD i r0)) (lrS (rowS.getD (i+1) r0)) = true := by
  intro i hi
  have hi : i < 39 := by omega
  interval_cases i
  exacts [iS_0, iS_1, iS_2, iS_3, iS_4, iS_5, iS_6, iS_7, iS_8, iS_9, iS_10, iS_11, iS_12, iS_13, iS_14, iS_15, iS_16, iS_17, iS_18, iS_19, iS_20, iS_21, iS_22, iS_23, iS_24, iS_25, iS_26, iS_27, iS_28, iS_29, iS_30, iS_31, iS_32, iS_33, iS_34, iS_35, iS_36, iS_37, iS_38]
theorem legL : ∀ i < 21, rowOK (lrL (rowL.getD i rl0)) = true := by
  intro i hi; interval_cases i
  exacts [pL_0, pL_1, pL_2, pL_3, pL_4, pL_5, pL_6, pL_7, pL_8, pL_9, pL_10, pL_11, pL_12, pL_13, pL_14, pL_15, pL_16, pL_17, pL_18, pL_19, pL_20]
theorem intL : ∀ i, i + 1 < 21 → intOK (lrL (rowL.getD i rl0)) (lrL (rowL.getD (i+1) rl0)) = true := by
  intro i hi
  have hi : i < 20 := by omega
  interval_cases i
  exacts [iL_0, iL_1, iL_2, iL_3, iL_4, iL_5, iL_6, iL_7, iL_8, iL_9, iL_10, iL_11, iL_12, iL_13, iL_14, iL_15, iL_16, iL_17, iL_18, iL_19]
/-- The remaining columns of the rows. -/
def oneColS (r r' : Row) (e : ℕ) : Bool := invOK r.x r.I && (invC r.x r'.x r.C && Nat.ble e r.e)
def oneColL (r r' : RowL) (e : ℕ) : Bool := invOK r.x r.I && (invC r.x r'.x r.C && Nat.ble e r.e)
theorem colS : ∀ i < 39, oneColS (rowS.getD i r0) (rowS.getD (i+1) r0) (iv axS i).e = true := by decide +kernel
theorem colL : ∀ i < 20, oneColL (rowL.getD i rl0) (rowL.getD (i+1) rl0) (iv axL i).e = true := by decide +kernel
theorem xS : ∀ i < 40, (rowS.getD i r0).x = (nd axS i).x := by decide +kernel
theorem xL : ∀ i < 21, (rowL.getD i rl0).x = (nd axL i).x := by decide +kernel
theorem endS : invOK (rowS.getD 39 r0).x (rowS.getD 39 r0).I = true := by decide +kernel
theorem endL : invOK (rowL.getD 20 rl0).x (rowL.getD 20 rl0).I = true := by decide +kernel

theorem mapS (i : ℕ) : (rowS.map lrS).getD i lr0 = lrS (rowS.getD i r0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]; cases rowS[i]? <;> rfl
theorem mapL (i : ℕ) : (rowL.map lrL).getD i lr0 = lrL (rowL.getD i rl0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]; cases rowL[i]? <;> rfl

theorem tabs : Tabs leg2 70 where
  S := {
    ax := axis_S
    len := rfl
    x := xS
    e := fun i hi => by
      have := colS i (by rw [lenS] at hi; omega)
      simp only [oneColS, Bool.and_eq_true] at this
      exact Nat.le_of_ble_eq_true this.2.2
    I := fun i hi => by
      rw [lenS] at hi
      rcases Nat.lt_or_ge i 39 with h | h
      · have := colS i h
        simp only [oneColS, Bool.and_eq_true] at this
        exact this.1
      · obtain rfl : i = 39 := by omega
        exact endS
    C := fun i hi => by
      have := colS i (by rw [lenS] at hi; omega)
      simp only [oneColS, Bool.and_eq_true] at this
      exact this.2.1
    B := by
      have := basis_of (L := axS) (T := rowS.map lrS) (by rw [List.length_map]; rfl) (fun i hi => by rw [mapS]; exact xS i hi) (fun i hi => by rw [mapS]; exact legS i (by rw [List.length_map] at hi; exact hi)) (fun i hi => by rw [mapS, mapS]; exact intS i (by rw [List.length_map] at hi; exact hi)) (fun i hi => (topS i (by rwa [lenS] at hi)).trans (by norm_num))
      simpa only [mapS, lrS] using this }
  L := {
    ax := axis_L
    len := rfl
    x := xL
    e := fun i hi => by
      have := colL i (by rw [lenL] at hi; omega)
      simp only [oneColL, Bool.and_eq_true] at this
      exact Nat.le_of_ble_eq_true this.2.2
    I := fun i hi => by
      rw [lenL] at hi
      rcases Nat.lt_or_ge i 20 with h | h
      · have := colL i h
        simp only [oneColL, Bool.and_eq_true] at this
        exact this.1
      · obtain rfl : i = 20 := by omega
        exact endL
    C := fun i hi => by
      have := colL i (by rw [lenL] at hi; omega)
      simp only [oneColL, Bool.and_eq_true] at this
      exact this.2.1
    B := by
      have := basis_of (L := axL) (T := rowL.map lrL) (by rw [List.length_map]; rfl) (fun i hi => by rw [mapL]; exact xL i hi) (fun i hi => by rw [mapL]; exact legL i (by rw [List.length_map] at hi; exact hi)) (fun i hi => by rw [mapL, mapL]; exact intL i (by rw [List.length_map] at hi; exact hi)) (fun i hi => (topL i (by rwa [lenL] at hi)).trans (by norm_num))
      simpa only [mapL, lrL] using this }
end T28.Face
#print axioms T28.Face.tabs
