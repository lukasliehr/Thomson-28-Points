import T28.GenRoot
import T28.GenUnit
import T28.GenZero
import T28.GenNone9
import T28.GenC00U0
import T28.GenC00U1
import T28.GenC00U2
import T28.GenC00U3
import T28.GenC00U4
import T28.GenC00U5
import T28.GenC00U6
import T28.GenC00U7
import T28.GenC00U8
import T28.GenC00U9
import T28.GenC00U10
import T28.GenC00U11
import T28.GenC00U12
import T28.GenC00U13
import T28.GenC00U14
import T28.GenC00U15
import T28.GenC00U16
import T28.GenC00U17
import T28.GenC00U18

/-! # Class 00: the hull of a minimizer is excluded by the test with nine labels, or it is a hull of the list, or its mirror image -/

set_option maxRecDepth 100000
set_option Elab.async false
namespace T28.Gen.C00
open Hull27 Finset

theorem good : goodHulls HH nH 0 = true := by decide +kernel
theorem h28 : ∀ k, cn N k ≤ 28 := by
  intro k; unfold cn N; rcases k - 4 with _ | _ | _ | _ | _ <;> simp
theorem e0 : encB w0_44 (stV R0 (cn N)) = true := by decide +kernel
theorem a0_0 : Closes C0 J w0_0 b0_0 h0_0 := unit_shut u0_0 trivial
theorem a0_1 : Closes C0 J w0_1 b0_1 h0_1 := unit_shut u0_1 trivial
theorem a0_2 : Closes C0 J w0_2 b0_2 h0_2 := unit_shut u0_2 trivial
theorem a0_3 : Closes C0 J w0_3 b0_3 h0_3 := unit_shut u0_3 ⟨a0_0, a0_1, a0_2, trivial⟩
theorem a0_4 : Closes C0 J w0_4 b0_4 h0_4 := unit_shut u0_4 trivial
theorem a0_5 : Closes C0 J w0_5 b0_5 h0_5 := unit_shut u0_5 trivial
theorem a0_6 : Closes C0 J w0_6 b0_6 h0_6 := unit_shut u0_6 ⟨a0_4, a0_5, trivial⟩
theorem a0_7 : Closes C0 J w0_7 b0_7 h0_7 := unit_shut u0_7 trivial
theorem a0_8 : Closes C0 J w0_8 b0_8 h0_8 := unit_shut u0_8 trivial
theorem a0_9 : Closes C0 J w0_9 b0_9 h0_9 := unit_shut u0_9 ⟨a0_7, a0_8, trivial⟩
theorem a0_10 : Closes C0 J w0_10 b0_10 h0_10 := unit_shut u0_10 trivial
theorem a0_11 : Closes C0 J w0_11 b0_11 h0_11 := unit_shut u0_11 trivial
theorem a0_12 : Closes C0 J w0_12 b0_12 h0_12 := unit_shut u0_12 trivial
theorem a0_13 : Closes C0 J w0_13 b0_13 h0_13 := unit_shut u0_13 trivial
theorem a0_14 : Closes C0 J w0_14 b0_14 h0_14 := unit_shut u0_14 trivial
theorem a0_15 : Closes C0 J w0_15 b0_15 h0_15 := unit_shut u0_15 trivial
theorem a0_16 : Closes C0 J w0_16 b0_16 h0_16 := unit_shut u0_16 ⟨a0_10, a0_11, a0_12, a0_13, a0_14, a0_15, trivial⟩
theorem a0_17 : Closes C0 J w0_17 b0_17 h0_17 := unit_shut u0_17 trivial
theorem a0_18 : Closes C0 J w0_18 b0_18 h0_18 := unit_shut u0_18 trivial
theorem a0_19 : Closes C0 J w0_19 b0_19 h0_19 := unit_shut u0_19 trivial
theorem a0_20 : Closes C0 J w0_20 b0_20 h0_20 := unit_shut u0_20 trivial
theorem a0_21 : Closes C0 J w0_21 b0_21 h0_21 := unit_shut u0_21 ⟨a0_20, trivial⟩
theorem a0_22 : Closes C0 J w0_22 b0_22 h0_22 := unit_shut u0_22 ⟨a0_3, a0_6, a0_9, a0_16, a0_17, a0_18, a0_19, a0_21, trivial⟩
theorem a0_23 : Closes C0 J w0_23 b0_23 h0_23 := unit_shut u0_23 trivial
theorem a0_24 : Closes C0 J w0_24 b0_24 h0_24 := unit_shut u0_24 trivial
theorem a0_25 : Closes C0 J w0_25 b0_25 h0_25 := unit_shut u0_25 trivial
theorem a0_26 : Closes C0 J w0_26 b0_26 h0_26 := unit_shut u0_26 trivial
theorem a0_27 : Closes C0 J w0_27 b0_27 h0_27 := unit_shut u0_27 ⟨a0_25, a0_26, trivial⟩
theorem a0_28 : Closes C0 J w0_28 b0_28 h0_28 := unit_shut u0_28 trivial
theorem a0_29 : Closes C0 J w0_29 b0_29 h0_29 := unit_shut u0_29 trivial
theorem a0_30 : Closes C0 J w0_30 b0_30 h0_30 := unit_shut u0_30 trivial
theorem a0_31 : Closes C0 J w0_31 b0_31 h0_31 := unit_shut u0_31 trivial
theorem a0_32 : Closes C0 J w0_32 b0_32 h0_32 := unit_shut u0_32 ⟨a0_31, trivial⟩
theorem a0_33 : Closes C0 J w0_33 b0_33 h0_33 := unit_shut u0_33 ⟨a0_23, a0_24, a0_27, a0_28, a0_29, a0_30, a0_32, trivial⟩
theorem a0_34 : Closes C0 J w0_34 b0_34 h0_34 := unit_shut u0_34 trivial
theorem a0_35 : Closes C0 J w0_35 b0_35 h0_35 := unit_shut u0_35 trivial
theorem a0_36 : Closes C0 J w0_36 b0_36 h0_36 := unit_shut u0_36 trivial
theorem a0_37 : Closes C0 J w0_37 b0_37 h0_37 := unit_shut u0_37 trivial
theorem a0_38 : Closes C0 J w0_38 b0_38 h0_38 := unit_shut u0_38 trivial
theorem a0_39 : Closes C0 J w0_39 b0_39 h0_39 := unit_shut u0_39 ⟨a0_37, a0_38, trivial⟩
theorem a0_40 : Closes C0 J w0_40 b0_40 h0_40 := unit_shut u0_40 trivial
theorem a0_41 : Closes C0 J w0_41 b0_41 h0_41 := unit_shut u0_41 trivial
theorem a0_42 : Closes C0 J w0_42 b0_42 h0_42 := unit_shut u0_42 trivial
theorem a0_43 : Closes C0 J w0_43 b0_43 h0_43 := unit_shut u0_43 ⟨a0_40, a0_41, a0_42, trivial⟩
theorem a0_44 : Closes C0 J w0_44 b0_44 h0_44 := unit_shut u0_44 ⟨a0_22, a0_33, a0_34, a0_35, a0_36, a0_39, a0_43, trivial⟩
theorem c0 : (⟨R0, C0⟩ : Stage).Closed J N := closed_shut e0 h28 a0_44
theorem a1_0 : Closes C0 J w1_0 b1_0 h1_0 := unit_shut u1_0 trivial
theorem a1_1 : Closes C0 J w1_1 b1_1 h1_1 := unit_shut u1_1 trivial
theorem a1_2 : Closes C0 J w1_2 b1_2 h1_2 := unit_shut u1_2 trivial
theorem a1_3 : Closes C0 J w1_3 b1_3 h1_3 := unit_shut u1_3 trivial
theorem a1_4 : Closes C0 J w1_4 b1_4 h1_4 := unit_shut u1_4 trivial
theorem a1_5 : Closes C0 J w1_5 b1_5 h1_5 := unit_shut u1_5 trivial
theorem a1_6 : Closes C0 J w1_6 b1_6 h1_6 := unit_shut u1_6 trivial
theorem a1_7 : Closes C0 J w1_7 b1_7 h1_7 := unit_shut u1_7 trivial
theorem a1_8 : Closes C0 J w1_8 b1_8 h1_8 := unit_shut u1_8 trivial
theorem a1_9 : Closes C0 J w1_9 b1_9 h1_9 := unit_shut u1_9 trivial
theorem a1_10 : Closes C0 J w1_10 b1_10 h1_10 := unit_shut u1_10 trivial
theorem a1_11 : Closes C0 J w1_11 b1_11 h1_11 := unit_shut u1_11 trivial
theorem a1_12 : Closes C0 J w1_12 b1_12 h1_12 := unit_shut u1_12 ⟨a1_0, a1_1, a1_2, a1_3, a1_4, a1_5, a1_6, a1_7, a1_8, a1_9, a1_10, a1_11, trivial⟩
theorem a1_13 : Closes C0 J w1_13 b1_13 h1_13 := unit_shut u1_13 trivial
theorem a1_14 : Closes C0 J w1_14 b1_14 h1_14 := unit_shut u1_14 trivial
theorem a1_15 : Closes C0 J w1_15 b1_15 h1_15 := unit_shut u1_15 trivial
theorem a1_16 : Closes C0 J w1_16 b1_16 h1_16 := unit_shut u1_16 trivial
theorem a1_17 : Closes C0 J w1_17 b1_17 h1_17 := unit_shut u1_17 trivial
theorem a1_18 : Closes C0 J w1_18 b1_18 h1_18 := unit_shut u1_18 trivial
theorem a1_19 : Closes C0 J w1_19 b1_19 h1_19 := unit_shut u1_19 ⟨a1_17, a1_18, trivial⟩
theorem a1_20 : Closes C0 J w1_20 b1_20 h1_20 := unit_shut u1_20 trivial
theorem a1_21 : Closes C0 J w1_21 b1_21 h1_21 := unit_shut u1_21 trivial
theorem a1_22 : Closes C0 J w1_22 b1_22 h1_22 := unit_shut u1_22 trivial
theorem a1_23 : Closes C0 J w1_23 b1_23 h1_23 := unit_shut u1_23 ⟨a1_20, a1_21, a1_22, trivial⟩
theorem a1_24 : Closes C0 J w1_24 b1_24 h1_24 := unit_shut u1_24 trivial
theorem a1_25 : Closes C0 J w1_25 b1_25 h1_25 := unit_shut u1_25 trivial
theorem a1_26 : Closes C0 J w1_26 b1_26 h1_26 := unit_shut u1_26 trivial
theorem a1_27 : Closes C0 J w1_27 b1_27 h1_27 := unit_shut u1_27 trivial
theorem a1_28 : Closes C0 J w1_28 b1_28 h1_28 := unit_shut u1_28 trivial
theorem a1_29 : Closes C0 J w1_29 b1_29 h1_29 := unit_shut u1_29 trivial
theorem a1_30 : Closes C0 J w1_30 b1_30 h1_30 := unit_shut u1_30 ⟨a1_24, a1_25, a1_26, a1_27, a1_28, a1_29, trivial⟩
theorem a1_31 : Closes C0 J w1_31 b1_31 h1_31 := unit_shut u1_31 trivial
theorem a1_32 : Closes C0 J w1_32 b1_32 h1_32 := unit_shut u1_32 trivial
theorem a1_33 : Closes C0 J w1_33 b1_33 h1_33 := unit_shut u1_33 trivial
theorem a1_34 : Closes C0 J w1_34 b1_34 h1_34 := unit_shut u1_34 ⟨a1_31, a1_32, a1_33, trivial⟩
theorem a1_35 : Closes C0 J w1_35 b1_35 h1_35 := unit_shut u1_35 trivial
theorem a1_36 : Closes C0 J w1_36 b1_36 h1_36 := unit_shut u1_36 trivial
theorem a1_37 : Closes C0 J w1_37 b1_37 h1_37 := unit_shut u1_37 trivial
theorem a1_38 : Closes C0 J w1_38 b1_38 h1_38 := unit_shut u1_38 trivial
theorem a1_39 : Closes C0 J w1_39 b1_39 h1_39 := unit_shut u1_39 trivial
theorem a1_40 : Closes C0 J w1_40 b1_40 h1_40 := unit_shut u1_40 ⟨a1_12, a1_13, a1_14, a1_15, a1_16, a1_19, a1_23, a1_30, a1_34, a1_35, a1_36, a1_37, a1_38, a1_39, trivial⟩
theorem c1 : (⟨R1, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a1_40
theorem a2_0 : Closes C0 J w2_0 b2_0 h2_0 := unit_shut u2_0 trivial
theorem a2_1 : Closes C0 J w2_1 b2_1 h2_1 := unit_shut u2_1 trivial
theorem a2_2 : Closes C0 J w2_2 b2_2 h2_2 := unit_shut u2_2 trivial
theorem a2_3 : Closes C0 J w2_3 b2_3 h2_3 := unit_shut u2_3 trivial
theorem a2_4 : Closes C0 J w2_4 b2_4 h2_4 := unit_shut u2_4 trivial
theorem a2_5 : Closes C0 J w2_5 b2_5 h2_5 := unit_shut u2_5 trivial
theorem a2_6 : Closes C0 J w2_6 b2_6 h2_6 := unit_shut u2_6 ⟨a2_4, a2_5, trivial⟩
theorem a2_7 : Closes C0 J w2_7 b2_7 h2_7 := unit_shut u2_7 trivial
theorem a2_8 : Closes C0 J w2_8 b2_8 h2_8 := unit_shut u2_8 trivial
theorem a2_9 : Closes C0 J w2_9 b2_9 h2_9 := unit_shut u2_9 trivial
theorem a2_10 : Closes C0 J w2_10 b2_10 h2_10 := unit_shut u2_10 ⟨a2_7, a2_8, a2_9, trivial⟩
theorem a2_11 : Closes C0 J w2_11 b2_11 h2_11 := unit_shut u2_11 trivial
theorem a2_12 : Closes C0 J w2_12 b2_12 h2_12 := unit_shut u2_12 trivial
theorem a2_13 : Closes C0 J w2_13 b2_13 h2_13 := unit_shut u2_13 trivial
theorem a2_14 : Closes C0 J w2_14 b2_14 h2_14 := unit_shut u2_14 trivial
theorem a2_15 : Closes C0 J w2_15 b2_15 h2_15 := unit_shut u2_15 trivial
theorem a2_16 : Closes C0 J w2_16 b2_16 h2_16 := unit_shut u2_16 ⟨a2_15, trivial⟩
theorem a2_17 : Closes C0 J w2_17 b2_17 h2_17 := unit_shut u2_17 trivial
theorem a2_18 : Closes C0 J w2_18 b2_18 h2_18 := unit_shut u2_18 trivial
theorem a2_19 : Closes C0 J w2_19 b2_19 h2_19 := unit_shut u2_19 ⟨a2_17, a2_18, trivial⟩
theorem a2_20 : Closes C0 J w2_20 b2_20 h2_20 := unit_shut u2_20 trivial
theorem a2_21 : Closes C0 J w2_21 b2_21 h2_21 := unit_shut u2_21 trivial
theorem a2_22 : Closes C0 J w2_22 b2_22 h2_22 := unit_shut u2_22 trivial
theorem a2_23 : Closes C0 J w2_23 b2_23 h2_23 := unit_shut u2_23 ⟨a2_19, a2_20, a2_21, a2_22, trivial⟩
theorem a2_24 : Closes C0 J w2_24 b2_24 h2_24 := unit_shut u2_24 ⟨a2_0, a2_1, a2_2, a2_3, a2_6, a2_10, a2_11, a2_12, a2_13, a2_14, a2_16, a2_23, trivial⟩
theorem c2 : (⟨R2, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a2_24
theorem a3_0 : Closes C0 J w3_0 b3_0 h3_0 := unit_shut u3_0 trivial
theorem a3_1 : Closes C0 J w3_1 b3_1 h3_1 := unit_shut u3_1 trivial
theorem a3_2 : Closes C0 J w3_2 b3_2 h3_2 := unit_shut u3_2 trivial
theorem a3_3 : Closes C0 J w3_3 b3_3 h3_3 := unit_shut u3_3 trivial
theorem a3_4 : Closes C0 J w3_4 b3_4 h3_4 := unit_shut u3_4 trivial
theorem a3_5 : Closes C0 J w3_5 b3_5 h3_5 := unit_shut u3_5 trivial
theorem a3_6 : Closes C0 J w3_6 b3_6 h3_6 := unit_shut u3_6 trivial
theorem a3_7 : Closes C0 J w3_7 b3_7 h3_7 := unit_shut u3_7 trivial
theorem a3_8 : Closes C0 J w3_8 b3_8 h3_8 := unit_shut u3_8 trivial
theorem a3_9 : Closes C0 J w3_9 b3_9 h3_9 := unit_shut u3_9 trivial
theorem a3_10 : Closes C0 J w3_10 b3_10 h3_10 := unit_shut u3_10 trivial
theorem a3_11 : Closes C0 J w3_11 b3_11 h3_11 := unit_shut u3_11 trivial
theorem a3_12 : Closes C0 J w3_12 b3_12 h3_12 := unit_shut u3_12 trivial
theorem a3_13 : Closes C0 J w3_13 b3_13 h3_13 := unit_shut u3_13 trivial
theorem a3_14 : Closes C0 J w3_14 b3_14 h3_14 := unit_shut u3_14 trivial
theorem a3_15 : Closes C0 J w3_15 b3_15 h3_15 := unit_shut u3_15 trivial
theorem a3_16 : Closes C0 J w3_16 b3_16 h3_16 := unit_shut u3_16 ⟨a3_0, a3_1, a3_2, a3_3, a3_4, a3_5, a3_6, a3_7, a3_8, a3_9, a3_10, a3_11, a3_12, a3_13, a3_14, a3_15, trivial⟩
theorem a3_17 : Closes C0 J w3_17 b3_17 h3_17 := unit_shut u3_17 trivial
theorem a3_18 : Closes C0 J w3_18 b3_18 h3_18 := unit_shut u3_18 trivial
theorem a3_19 : Closes C0 J w3_19 b3_19 h3_19 := unit_shut u3_19 trivial
theorem a3_20 : Closes C0 J w3_20 b3_20 h3_20 := unit_shut u3_20 trivial
theorem a3_21 : Closes C0 J w3_21 b3_21 h3_21 := unit_shut u3_21 trivial
theorem a3_22 : Closes C0 J w3_22 b3_22 h3_22 := unit_shut u3_22 trivial
theorem a3_23 : Closes C0 J w3_23 b3_23 h3_23 := unit_shut u3_23 ⟨a3_16, a3_17, a3_18, a3_19, a3_20, a3_21, a3_22, trivial⟩
theorem c3 : (⟨R3, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a3_23
theorem a4_0 : Closes C0 J w4_0 b4_0 h4_0 := unit_shut u4_0 trivial
theorem a4_1 : Closes C0 J w4_1 b4_1 h4_1 := unit_shut u4_1 trivial
theorem a4_2 : Closes C0 J w4_2 b4_2 h4_2 := unit_shut u4_2 trivial
theorem a4_3 : Closes C0 J w4_3 b4_3 h4_3 := unit_shut u4_3 trivial
theorem a4_4 : Closes C0 J w4_4 b4_4 h4_4 := unit_shut u4_4 trivial
theorem a4_5 : Closes C0 J w4_5 b4_5 h4_5 := unit_shut u4_5 trivial
theorem a4_6 : Closes C0 J w4_6 b4_6 h4_6 := unit_shut u4_6 ⟨a4_0, a4_1, a4_2, a4_3, a4_4, a4_5, trivial⟩
theorem a4_7 : Closes C0 J w4_7 b4_7 h4_7 := unit_shut u4_7 trivial
theorem a4_8 : Closes C0 J w4_8 b4_8 h4_8 := unit_shut u4_8 ⟨a4_7, trivial⟩
theorem a4_9 : Closes C0 J w4_9 b4_9 h4_9 := unit_shut u4_9 ⟨a4_6, a4_8, trivial⟩
theorem c4 : (⟨R4, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a4_9
theorem a5_0 : Closes C0 J w5_0 b5_0 h5_0 := unit_shut u5_0 trivial
theorem a5_1 : Closes C0 J w5_1 b5_1 h5_1 := unit_shut u5_1 trivial
theorem a5_2 : Closes C0 J w5_2 b5_2 h5_2 := unit_shut u5_2 trivial
theorem a5_3 : Closes C0 J w5_3 b5_3 h5_3 := unit_shut u5_3 trivial
theorem a5_4 : Closes C0 J w5_4 b5_4 h5_4 := unit_shut u5_4 trivial
theorem a5_5 : Closes C0 J w5_5 b5_5 h5_5 := unit_shut u5_5 trivial
theorem a5_6 : Closes C0 J w5_6 b5_6 h5_6 := unit_shut u5_6 ⟨a5_0, a5_1, a5_2, a5_3, a5_4, a5_5, trivial⟩
theorem a5_7 : Closes C0 J w5_7 b5_7 h5_7 := unit_shut u5_7 trivial
theorem a5_8 : Closes C0 J w5_8 b5_8 h5_8 := unit_shut u5_8 ⟨a5_6, a5_7, trivial⟩
theorem c5 : (⟨R5, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a5_8
theorem a6_0 : Closes C0 J w6_0 b6_0 h6_0 := unit_shut u6_0 trivial
theorem a6_1 : Closes C0 J w6_1 b6_1 h6_1 := unit_shut u6_1 ⟨a6_0, trivial⟩
theorem c6 : (⟨R6, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a6_1
theorem a7_0 : Closes C0 J w7_0 b7_0 h7_0 := unit_shut u7_0 trivial
theorem c7 : (⟨R7, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a7_0
def Q0 : List (List ℕ) := [R0, R1, R2, R3, R4, R5, R6, R7]
theorem q0 : Shuts J N C0 Q0 := .cons c0 (.cons c1 (.cons c2 (.cons c3 (.cons c4 (.cons c5 (.cons c6 (.cons c7 (.nil))))))))
theorem search : Search J C00 N :=
  roots_ok (rh := 5) (R := Q0) tabOk_C00 (q0)
    (by decide +kernel) (by norm_num) (by norm_num) (by decide)
/-- **The hull of a minimizer of this class is one of the hulls of the list.** -/
theorem among (h07 : Known) : Among HH nH 0 0 := search_zero h07 search good rfl rfl (none9 h07)

end T28.Gen.C00
#print axioms T28.Gen.C00.among
