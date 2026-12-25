import T28.GenRoot
import T28.GenUnit
import T28.GenZero
import T28.GenNone9
import T28.GenC01U0
import T28.GenC01U1
import T28.GenC01U2
import T28.GenC01U3
import T28.GenC01U4
import T28.GenC01U5
import T28.GenC01U6
import T28.GenC01U7
import T28.GenC01U8
import T28.GenC01U9
import T28.GenC01U10
import T28.GenC01U11
import T28.GenC01U12
import T28.GenC01U13
import T28.GenC01U14
import T28.GenC01U15
import T28.GenC01U16
import T28.GenC01U17
import T28.GenC01U18
import T28.GenC01U19
import T28.GenC01U20
import T28.GenC01U21
import T28.GenC01U22
import T28.GenC01U23
import T28.GenC01U24
import T28.GenC01U25
import T28.GenC01U26

/-! # Class 01: the hull of a minimizer is excluded by the test with nine labels, or it is a hull of the list, or its mirror image -/

set_option maxRecDepth 100000
set_option Elab.async false
namespace T28.Gen.C01
open Hull27 Finset

theorem good : goodHulls HH nH 0 = true := by decide +kernel
theorem h28 : ∀ k, cn N k ≤ 28 := by
  intro k; unfold cn N; rcases k - 4 with _ | _ | _ | _ | _ <;> simp
theorem e0 : encB w0_4 (stV R0 (cn N)) = true := by decide +kernel
theorem a0_0 : Closes C0 J w0_0 b0_0 h0_0 := unit_shut u0_0 trivial
theorem a0_1 : Closes C0 J w0_1 b0_1 h0_1 := unit_shut u0_1 trivial
theorem a0_2 : Closes C0 J w0_2 b0_2 h0_2 := unit_shut u0_2 ⟨a0_1, trivial⟩
theorem a0_3 : Closes C0 J w0_3 b0_3 h0_3 := unit_shut u0_3 ⟨a0_0, a0_2, trivial⟩
theorem a0_4 : Closes C0 J w0_4 b0_4 h0_4 := unit_shut u0_4 ⟨a0_3, trivial⟩
theorem c0 : (⟨R0, C0⟩ : Stage).Closed J N := closed_shut e0 h28 a0_4
theorem a1_0 : Closes C0 J w1_0 b1_0 h1_0 := unit_shut u1_0 trivial
theorem a1_1 : Closes C0 J w1_1 b1_1 h1_1 := unit_shut u1_1 trivial
theorem a1_2 : Closes C0 J w1_2 b1_2 h1_2 := unit_shut u1_2 trivial
theorem a1_3 : Closes C0 J w1_3 b1_3 h1_3 := unit_shut u1_3 trivial
theorem a1_4 : Closes C0 J w1_4 b1_4 h1_4 := unit_shut u1_4 trivial
theorem a1_5 : Closes C0 J w1_5 b1_5 h1_5 := unit_shut u1_5 ⟨a1_0, a1_1, a1_2, a1_3, a1_4, trivial⟩
theorem a1_6 : Closes C0 J w1_6 b1_6 h1_6 := unit_shut u1_6 ⟨a1_5, trivial⟩
theorem c1 : (⟨R1, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a1_6
theorem a2_0 : Closes C0 J w2_0 b2_0 h2_0 := unit_shut u2_0 trivial
theorem a2_1 : Closes C0 J w2_1 b2_1 h2_1 := unit_shut u2_1 trivial
theorem a2_2 : Closes C0 J w2_2 b2_2 h2_2 := unit_shut u2_2 trivial
theorem a2_3 : Closes C0 J w2_3 b2_3 h2_3 := unit_shut u2_3 trivial
theorem a2_4 : Closes C0 J w2_4 b2_4 h2_4 := unit_shut u2_4 ⟨a2_1, a2_2, a2_3, trivial⟩
theorem a2_5 : Closes C0 J w2_5 b2_5 h2_5 := unit_shut u2_5 trivial
theorem a2_6 : Closes C0 J w2_6 b2_6 h2_6 := unit_shut u2_6 trivial
theorem a2_7 : Closes C0 J w2_7 b2_7 h2_7 := unit_shut u2_7 trivial
theorem a2_8 : Closes C0 J w2_8 b2_8 h2_8 := unit_shut u2_8 trivial
theorem a2_9 : Closes C0 J w2_9 b2_9 h2_9 := unit_shut u2_9 trivial
theorem a2_10 : Closes C0 J w2_10 b2_10 h2_10 := unit_shut u2_10 ⟨a2_7, a2_8, a2_9, trivial⟩
theorem a2_11 : Closes C0 J w2_11 b2_11 h2_11 := unit_shut u2_11 ⟨a2_0, a2_4, a2_5, a2_6, a2_10, trivial⟩
theorem c2 : (⟨R2, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a2_11
theorem a3_0 : Closes C0 J w3_0 b3_0 h3_0 := unit_shut u3_0 trivial
theorem a3_1 : Closes C0 J w3_1 b3_1 h3_1 := unit_shut u3_1 trivial
theorem a3_2 : Closes C0 J w3_2 b3_2 h3_2 := unit_shut u3_2 trivial
theorem a3_3 : Closes C0 J w3_3 b3_3 h3_3 := unit_shut u3_3 trivial
theorem a3_4 : Closes C0 J w3_4 b3_4 h3_4 := unit_shut u3_4 trivial
theorem a3_5 : Closes C0 J w3_5 b3_5 h3_5 := unit_shut u3_5 trivial
theorem a3_6 : Closes C0 J w3_6 b3_6 h3_6 := unit_shut u3_6 trivial
theorem a3_7 : Closes C0 J w3_7 b3_7 h3_7 := unit_shut u3_7 ⟨a3_4, a3_5, a3_6, trivial⟩
theorem a3_8 : Closes C0 J w3_8 b3_8 h3_8 := unit_shut u3_8 trivial
theorem a3_9 : Closes C0 J w3_9 b3_9 h3_9 := unit_shut u3_9 trivial
theorem a3_10 : Closes C0 J w3_10 b3_10 h3_10 := unit_shut u3_10 trivial
theorem a3_11 : Closes C0 J w3_11 b3_11 h3_11 := unit_shut u3_11 trivial
theorem a3_12 : Closes C0 J w3_12 b3_12 h3_12 := unit_shut u3_12 trivial
theorem a3_13 : Closes C0 J w3_13 b3_13 h3_13 := unit_shut u3_13 ⟨a3_11, a3_12, trivial⟩
theorem a3_14 : Closes C0 J w3_14 b3_14 h3_14 := unit_shut u3_14 ⟨a3_0, a3_1, a3_2, a3_3, a3_7, a3_8, a3_9, a3_10, a3_13, trivial⟩
theorem a3_15 : Closes C0 J w3_15 b3_15 h3_15 := unit_shut u3_15 trivial
theorem a3_16 : Closes C0 J w3_16 b3_16 h3_16 := unit_shut u3_16 trivial
theorem a3_17 : Closes C0 J w3_17 b3_17 h3_17 := unit_shut u3_17 trivial
theorem a3_18 : Closes C0 J w3_18 b3_18 h3_18 := unit_shut u3_18 trivial
theorem a3_19 : Closes C0 J w3_19 b3_19 h3_19 := unit_shut u3_19 ⟨a3_15, a3_16, a3_17, a3_18, trivial⟩
theorem a3_20 : Closes C0 J w3_20 b3_20 h3_20 := unit_shut u3_20 trivial
theorem a3_21 : Closes C0 J w3_21 b3_21 h3_21 := unit_shut u3_21 trivial
theorem a3_22 : Closes C0 J w3_22 b3_22 h3_22 := unit_shut u3_22 trivial
theorem a3_23 : Closes C0 J w3_23 b3_23 h3_23 := unit_shut u3_23 ⟨a3_20, a3_21, a3_22, trivial⟩
theorem a3_24 : Closes C0 J w3_24 b3_24 h3_24 := unit_shut u3_24 trivial
theorem a3_25 : Closes C0 J w3_25 b3_25 h3_25 := unit_shut u3_25 trivial
theorem a3_26 : Closes C0 J w3_26 b3_26 h3_26 := unit_shut u3_26 trivial
theorem a3_27 : Closes C0 J w3_27 b3_27 h3_27 := unit_shut u3_27 ⟨a3_24, a3_25, a3_26, trivial⟩
theorem a3_28 : Closes C0 J w3_28 b3_28 h3_28 := unit_shut u3_28 trivial
theorem a3_29 : Closes C0 J w3_29 b3_29 h3_29 := unit_shut u3_29 ⟨a3_14, a3_19, a3_23, a3_27, a3_28, trivial⟩
theorem c3 : (⟨R3, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a3_29
theorem a4_0 : Closes C0 J w4_0 b4_0 h4_0 := unit_shut u4_0 trivial
theorem a4_1 : Closes C0 J w4_1 b4_1 h4_1 := unit_shut u4_1 trivial
theorem a4_2 : Closes C0 J w4_2 b4_2 h4_2 := unit_shut u4_2 trivial
theorem a4_3 : Closes C0 J w4_3 b4_3 h4_3 := unit_shut u4_3 trivial
theorem a4_4 : Closes C0 J w4_4 b4_4 h4_4 := unit_shut u4_4 trivial
theorem a4_5 : Closes C0 J w4_5 b4_5 h4_5 := unit_shut u4_5 trivial
theorem a4_6 : Closes C0 J w4_6 b4_6 h4_6 := unit_shut u4_6 ⟨a4_4, a4_5, trivial⟩
theorem a4_7 : Closes C0 J w4_7 b4_7 h4_7 := unit_shut u4_7 trivial
theorem a4_8 : Closes C0 J w4_8 b4_8 h4_8 := unit_shut u4_8 trivial
theorem a4_9 : Closes C0 J w4_9 b4_9 h4_9 := unit_shut u4_9 ⟨a4_0, a4_1, a4_2, a4_3, a4_6, a4_7, a4_8, trivial⟩
theorem a4_10 : Closes C0 J w4_10 b4_10 h4_10 := unit_shut u4_10 ⟨a4_9, trivial⟩
theorem c4 : (⟨R4, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a4_10
theorem a5_0 : Closes C0 J w5_0 b5_0 h5_0 := unit_shut u5_0 trivial
theorem a5_1 : Closes C0 J w5_1 b5_1 h5_1 := unit_shut u5_1 trivial
theorem a5_2 : Closes C0 J w5_2 b5_2 h5_2 := unit_shut u5_2 trivial
theorem a5_3 : Closes C0 J w5_3 b5_3 h5_3 := unit_shut u5_3 trivial
theorem a5_4 : Closes C0 J w5_4 b5_4 h5_4 := unit_shut u5_4 trivial
theorem a5_5 : Closes C0 J w5_5 b5_5 h5_5 := unit_shut u5_5 trivial
theorem a5_6 : Closes C0 J w5_6 b5_6 h5_6 := unit_shut u5_6 trivial
theorem a5_7 : Closes C0 J w5_7 b5_7 h5_7 := unit_shut u5_7 ⟨a5_6, trivial⟩
theorem a5_8 : Closes C0 J w5_8 b5_8 h5_8 := unit_shut u5_8 trivial
theorem a5_9 : Closes C0 J w5_9 b5_9 h5_9 := unit_shut u5_9 trivial
theorem a5_10 : Closes C0 J w5_10 b5_10 h5_10 := unit_shut u5_10 trivial
theorem a5_11 : Closes C0 J w5_11 b5_11 h5_11 := unit_shut u5_11 ⟨a5_10, trivial⟩
theorem a5_12 : Closes C0 J w5_12 b5_12 h5_12 := unit_shut u5_12 trivial
theorem a5_13 : Closes C0 J w5_13 b5_13 h5_13 := unit_shut u5_13 trivial
theorem a5_14 : Closes C0 J w5_14 b5_14 h5_14 := unit_shut u5_14 trivial
theorem a5_15 : Closes C0 J w5_15 b5_15 h5_15 := unit_shut u5_15 ⟨a5_8, a5_9, a5_11, a5_12, a5_13, a5_14, trivial⟩
theorem a5_16 : Closes C0 J w5_16 b5_16 h5_16 := unit_shut u5_16 trivial
theorem a5_17 : Closes C0 J w5_17 b5_17 h5_17 := unit_shut u5_17 trivial
theorem a5_18 : Closes C0 J w5_18 b5_18 h5_18 := unit_shut u5_18 trivial
theorem a5_19 : Closes C0 J w5_19 b5_19 h5_19 := unit_shut u5_19 ⟨a5_18, trivial⟩
theorem a5_20 : Closes C0 J w5_20 b5_20 h5_20 := unit_shut u5_20 trivial
theorem a5_21 : Closes C0 J w5_21 b5_21 h5_21 := unit_shut u5_21 trivial
theorem a5_22 : Closes C0 J w5_22 b5_22 h5_22 := unit_shut u5_22 trivial
theorem a5_23 : Closes C0 J w5_23 b5_23 h5_23 := unit_shut u5_23 ⟨a5_16, a5_17, a5_19, a5_20, a5_21, a5_22, trivial⟩
theorem a5_24 : Closes C0 J w5_24 b5_24 h5_24 := unit_shut u5_24 trivial
theorem a5_25 : Closes C0 J w5_25 b5_25 h5_25 := unit_shut u5_25 trivial
theorem a5_26 : Closes C0 J w5_26 b5_26 h5_26 := unit_shut u5_26 trivial
theorem a5_27 : Closes C0 J w5_27 b5_27 h5_27 := unit_shut u5_27 trivial
theorem a5_28 : Closes C0 J w5_28 b5_28 h5_28 := unit_shut u5_28 ⟨a5_24, a5_25, a5_26, a5_27, trivial⟩
theorem a5_29 : Closes C0 J w5_29 b5_29 h5_29 := unit_shut u5_29 ⟨a5_0, a5_1, a5_2, a5_3, a5_4, a5_5, a5_7, a5_15, a5_23, a5_28, trivial⟩
theorem c5 : (⟨R5, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a5_29
theorem a6_0 : Closes C0 J w6_0 b6_0 h6_0 := unit_shut u6_0 trivial
theorem a6_1 : Closes C0 J w6_1 b6_1 h6_1 := unit_shut u6_1 trivial
theorem a6_2 : Closes C0 J w6_2 b6_2 h6_2 := unit_shut u6_2 ⟨a6_0, a6_1, trivial⟩
theorem a6_3 : Closes C0 J w6_3 b6_3 h6_3 := unit_shut u6_3 trivial
theorem a6_4 : Closes C0 J w6_4 b6_4 h6_4 := unit_shut u6_4 trivial
theorem a6_5 : Closes C0 J w6_5 b6_5 h6_5 := unit_shut u6_5 ⟨a6_3, a6_4, trivial⟩
theorem a6_6 : Closes C0 J w6_6 b6_6 h6_6 := unit_shut u6_6 trivial
theorem a6_7 : Closes C0 J w6_7 b6_7 h6_7 := unit_shut u6_7 ⟨a6_6, trivial⟩
theorem a6_8 : Closes C0 J w6_8 b6_8 h6_8 := unit_shut u6_8 trivial
theorem a6_9 : Closes C0 J w6_9 b6_9 h6_9 := unit_shut u6_9 trivial
theorem a6_10 : Closes C0 J w6_10 b6_10 h6_10 := unit_shut u6_10 ⟨a6_8, a6_9, trivial⟩
theorem a6_11 : Closes C0 J w6_11 b6_11 h6_11 := unit_shut u6_11 trivial
theorem a6_12 : Closes C0 J w6_12 b6_12 h6_12 := unit_shut u6_12 ⟨a6_11, trivial⟩
theorem a6_13 : Closes C0 J w6_13 b6_13 h6_13 := unit_shut u6_13 ⟨a6_10, a6_12, trivial⟩
theorem a6_14 : Closes C0 J w6_14 b6_14 h6_14 := unit_shut u6_14 ⟨a6_2, a6_5, a6_7, a6_13, trivial⟩
theorem c6 : (⟨R6, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a6_14
theorem a7_0 : Closes C0 J w7_0 b7_0 h7_0 := unit_shut u7_0 trivial
theorem a7_1 : Closes C0 J w7_1 b7_1 h7_1 := unit_shut u7_1 trivial
theorem a7_2 : Closes C0 J w7_2 b7_2 h7_2 := unit_shut u7_2 trivial
theorem a7_3 : Closes C0 J w7_3 b7_3 h7_3 := unit_shut u7_3 trivial
theorem a7_4 : Closes C0 J w7_4 b7_4 h7_4 := unit_shut u7_4 trivial
theorem a7_5 : Closes C0 J w7_5 b7_5 h7_5 := unit_shut u7_5 trivial
theorem a7_6 : Closes C0 J w7_6 b7_6 h7_6 := unit_shut u7_6 ⟨a7_4, a7_5, trivial⟩
theorem a7_7 : Closes C0 J w7_7 b7_7 h7_7 := unit_shut u7_7 trivial
theorem a7_8 : Closes C0 J w7_8 b7_8 h7_8 := unit_shut u7_8 trivial
theorem a7_9 : Closes C0 J w7_9 b7_9 h7_9 := unit_shut u7_9 trivial
theorem a7_10 : Closes C0 J w7_10 b7_10 h7_10 := unit_shut u7_10 trivial
theorem a7_11 : Closes C0 J w7_11 b7_11 h7_11 := unit_shut u7_11 ⟨a7_10, trivial⟩
theorem a7_12 : Closes C0 J w7_12 b7_12 h7_12 := unit_shut u7_12 trivial
theorem a7_13 : Closes C0 J w7_13 b7_13 h7_13 := unit_shut u7_13 trivial
theorem a7_14 : Closes C0 J w7_14 b7_14 h7_14 := unit_shut u7_14 trivial
theorem a7_15 : Closes C0 J w7_15 b7_15 h7_15 := unit_shut u7_15 trivial
theorem a7_16 : Closes C0 J w7_16 b7_16 h7_16 := unit_shut u7_16 ⟨a7_15, trivial⟩
theorem a7_17 : Closes C0 J w7_17 b7_17 h7_17 := unit_shut u7_17 trivial
theorem a7_18 : Closes C0 J w7_18 b7_18 h7_18 := unit_shut u7_18 ⟨a7_17, trivial⟩
theorem a7_19 : Closes C0 J w7_19 b7_19 h7_19 := unit_shut u7_19 ⟨a7_18, trivial⟩
theorem a7_20 : Closes C0 J w7_20 b7_20 h7_20 := unit_shut u7_20 ⟨a7_0, a7_1, a7_2, a7_3, a7_6, a7_7, a7_8, a7_9, a7_11, a7_12, a7_13, a7_14, a7_16, a7_19, trivial⟩
theorem a7_21 : Closes C0 J w7_21 b7_21 h7_21 := unit_shut u7_21 ⟨a7_20, trivial⟩
theorem c7 : (⟨R7, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a7_21
theorem a8_0 : Closes C0 J w8_0 b8_0 h8_0 := unit_shut u8_0 trivial
theorem a8_1 : Closes C0 J w8_1 b8_1 h8_1 := unit_shut u8_1 trivial
theorem a8_2 : Closes C0 J w8_2 b8_2 h8_2 := unit_shut u8_2 ⟨a8_0, a8_1, trivial⟩
theorem a8_3 : Closes C0 J w8_3 b8_3 h8_3 := unit_shut u8_3 trivial
theorem a8_4 : Closes C0 J w8_4 b8_4 h8_4 := unit_shut u8_4 trivial
theorem a8_5 : Closes C0 J w8_5 b8_5 h8_5 := unit_shut u8_5 ⟨a8_3, a8_4, trivial⟩
theorem a8_6 : Closes C0 J w8_6 b8_6 h8_6 := unit_shut u8_6 trivial
theorem a8_7 : Closes C0 J w8_7 b8_7 h8_7 := unit_shut u8_7 trivial
theorem a8_8 : Closes C0 J w8_8 b8_8 h8_8 := unit_shut u8_8 trivial
theorem a8_9 : Closes C0 J w8_9 b8_9 h8_9 := unit_shut u8_9 trivial
theorem a8_10 : Closes C0 J w8_10 b8_10 h8_10 := unit_shut u8_10 ⟨a8_9, trivial⟩
theorem a8_11 : Closes C0 J w8_11 b8_11 h8_11 := unit_shut u8_11 ⟨a8_2, a8_5, a8_6, a8_7, a8_8, a8_10, trivial⟩
theorem c8 : (⟨R8, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a8_11
theorem a9_0 : Closes C0 J w9_0 b9_0 h9_0 := unit_shut u9_0 trivial
theorem a9_1 : Closes C0 J w9_1 b9_1 h9_1 := unit_shut u9_1 trivial
theorem a9_2 : Closes C0 J w9_2 b9_2 h9_2 := unit_shut u9_2 trivial
theorem a9_3 : Closes C0 J w9_3 b9_3 h9_3 := unit_shut u9_3 trivial
theorem a9_4 : Closes C0 J w9_4 b9_4 h9_4 := unit_shut u9_4 trivial
theorem a9_5 : Closes C0 J w9_5 b9_5 h9_5 := unit_shut u9_5 trivial
theorem a9_6 : Closes C0 J w9_6 b9_6 h9_6 := unit_shut u9_6 ⟨a9_3, a9_4, a9_5, trivial⟩
theorem a9_7 : Closes C0 J w9_7 b9_7 h9_7 := unit_shut u9_7 trivial
theorem a9_8 : Closes C0 J w9_8 b9_8 h9_8 := unit_shut u9_8 trivial
theorem a9_9 : Closes C0 J w9_9 b9_9 h9_9 := unit_shut u9_9 trivial
theorem a9_10 : Closes C0 J w9_10 b9_10 h9_10 := unit_shut u9_10 trivial
theorem a9_11 : Closes C0 J w9_11 b9_11 h9_11 := unit_shut u9_11 ⟨a9_0, a9_1, a9_2, a9_6, a9_7, a9_8, a9_9, a9_10, trivial⟩
theorem c9 : (⟨R9, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a9_11
theorem a10_0 : Closes C0 J w10_0 b10_0 h10_0 := unit_shut u10_0 trivial
theorem a10_1 : Closes C0 J w10_1 b10_1 h10_1 := unit_shut u10_1 trivial
theorem a10_2 : Closes C0 J w10_2 b10_2 h10_2 := unit_shut u10_2 trivial
theorem a10_3 : Closes C0 J w10_3 b10_3 h10_3 := unit_shut u10_3 trivial
theorem a10_4 : Closes C0 J w10_4 b10_4 h10_4 := unit_shut u10_4 trivial
theorem a10_5 : Closes C0 J w10_5 b10_5 h10_5 := unit_shut u10_5 trivial
theorem a10_6 : Closes C0 J w10_6 b10_6 h10_6 := unit_shut u10_6 trivial
theorem a10_7 : Closes C0 J w10_7 b10_7 h10_7 := unit_shut u10_7 ⟨a10_4, a10_5, a10_6, trivial⟩
theorem a10_8 : Closes C0 J w10_8 b10_8 h10_8 := unit_shut u10_8 trivial
theorem a10_9 : Closes C0 J w10_9 b10_9 h10_9 := unit_shut u10_9 trivial
theorem a10_10 : Closes C0 J w10_10 b10_10 h10_10 := unit_shut u10_10 trivial
theorem a10_11 : Closes C0 J w10_11 b10_11 h10_11 := unit_shut u10_11 trivial
theorem a10_12 : Closes C0 J w10_12 b10_12 h10_12 := unit_shut u10_12 ⟨a10_8, a10_9, a10_10, a10_11, trivial⟩
theorem a10_13 : Closes C0 J w10_13 b10_13 h10_13 := unit_shut u10_13 trivial
theorem a10_14 : Closes C0 J w10_14 b10_14 h10_14 := unit_shut u10_14 trivial
theorem a10_15 : Closes C0 J w10_15 b10_15 h10_15 := unit_shut u10_15 trivial
theorem a10_16 : Closes C0 J w10_16 b10_16 h10_16 := unit_shut u10_16 trivial
theorem a10_17 : Closes C0 J w10_17 b10_17 h10_17 := unit_shut u10_17 trivial
theorem a10_18 : Closes C0 J w10_18 b10_18 h10_18 := unit_shut u10_18 ⟨a10_17, trivial⟩
theorem a10_19 : Closes C0 J w10_19 b10_19 h10_19 := unit_shut u10_19 ⟨a10_0, a10_1, a10_2, a10_3, a10_7, a10_12, a10_13, a10_14, a10_15, a10_16, a10_18, trivial⟩
theorem a10_20 : Closes C0 J w10_20 b10_20 h10_20 := unit_shut u10_20 ⟨a10_19, trivial⟩
theorem c10 : (⟨R10, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a10_20
theorem a11_0 : Closes C0 J w11_0 b11_0 h11_0 := unit_shut u11_0 trivial
theorem a11_1 : Closes C0 J w11_1 b11_1 h11_1 := unit_shut u11_1 trivial
theorem a11_2 : Closes C0 J w11_2 b11_2 h11_2 := unit_shut u11_2 trivial
theorem a11_3 : Closes C0 J w11_3 b11_3 h11_3 := unit_shut u11_3 ⟨a11_2, trivial⟩
theorem a11_4 : Closes C0 J w11_4 b11_4 h11_4 := unit_shut u11_4 trivial
theorem a11_5 : Closes C0 J w11_5 b11_5 h11_5 := unit_shut u11_5 trivial
theorem a11_6 : Closes C0 J w11_6 b11_6 h11_6 := unit_shut u11_6 ⟨a11_4, a11_5, trivial⟩
theorem a11_7 : Closes C0 J w11_7 b11_7 h11_7 := unit_shut u11_7 trivial
theorem a11_8 : Closes C0 J w11_8 b11_8 h11_8 := unit_shut u11_8 ⟨a11_7, trivial⟩
theorem a11_9 : Closes C0 J w11_9 b11_9 h11_9 := unit_shut u11_9 trivial
theorem a11_10 : Closes C0 J w11_10 b11_10 h11_10 := unit_shut u11_10 trivial
theorem a11_11 : Closes C0 J w11_11 b11_11 h11_11 := unit_shut u11_11 ⟨a11_0, a11_1, a11_3, a11_6, a11_8, a11_9, a11_10, trivial⟩
theorem c11 : (⟨R11, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a11_11
theorem a12_0 : Closes C0 J w12_0 b12_0 h12_0 := unit_shut u12_0 trivial
theorem a12_1 : Closes C0 J w12_1 b12_1 h12_1 := unit_shut u12_1 trivial
theorem a12_2 : Closes C0 J w12_2 b12_2 h12_2 := unit_shut u12_2 trivial
theorem a12_3 : Closes C0 J w12_3 b12_3 h12_3 := unit_shut u12_3 trivial
theorem a12_4 : Closes C0 J w12_4 b12_4 h12_4 := unit_shut u12_4 ⟨a12_3, trivial⟩
theorem a12_5 : Closes C0 J w12_5 b12_5 h12_5 := unit_shut u12_5 trivial
theorem a12_6 : Closes C0 J w12_6 b12_6 h12_6 := unit_shut u12_6 ⟨a12_5, trivial⟩
theorem a12_7 : Closes C0 J w12_7 b12_7 h12_7 := unit_shut u12_7 ⟨a12_0, a12_1, a12_2, a12_4, a12_6, trivial⟩
theorem a12_8 : Closes C0 J w12_8 b12_8 h12_8 := unit_shut u12_8 ⟨a12_7, trivial⟩
theorem c12 : (⟨R12, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a12_8
theorem a13_0 : Closes C0 J w13_0 b13_0 h13_0 := unit_shut u13_0 trivial
theorem a13_1 : Closes C0 J w13_1 b13_1 h13_1 := unit_shut u13_1 trivial
theorem a13_2 : Closes C0 J w13_2 b13_2 h13_2 := unit_shut u13_2 trivial
theorem a13_3 : Closes C0 J w13_3 b13_3 h13_3 := unit_shut u13_3 trivial
theorem a13_4 : Closes C0 J w13_4 b13_4 h13_4 := unit_shut u13_4 ⟨a13_3, trivial⟩
theorem a13_5 : Closes C0 J w13_5 b13_5 h13_5 := unit_shut u13_5 trivial
theorem a13_6 : Closes C0 J w13_6 b13_6 h13_6 := unit_shut u13_6 ⟨a13_5, trivial⟩
theorem a13_7 : Closes C0 J w13_7 b13_7 h13_7 := unit_shut u13_7 ⟨a13_0, a13_1, a13_2, a13_4, a13_6, trivial⟩
theorem a13_8 : Closes C0 J w13_8 b13_8 h13_8 := unit_shut u13_8 trivial
theorem a13_9 : Closes C0 J w13_9 b13_9 h13_9 := unit_shut u13_9 ⟨a13_8, trivial⟩
theorem a13_10 : Closes C0 J w13_10 b13_10 h13_10 := unit_shut u13_10 ⟨a13_9, trivial⟩
theorem a13_11 : Closes C0 J w13_11 b13_11 h13_11 := unit_shut u13_11 ⟨a13_7, a13_10, trivial⟩
theorem c13 : (⟨R13, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a13_11
theorem a14_0 : Closes C0 J w14_0 b14_0 h14_0 := unit_shut u14_0 trivial
theorem a14_1 : Closes C0 J w14_1 b14_1 h14_1 := unit_shut u14_1 trivial
theorem a14_2 : Closes C0 J w14_2 b14_2 h14_2 := unit_shut u14_2 trivial
theorem a14_3 : Closes C0 J w14_3 b14_3 h14_3 := unit_shut u14_3 trivial
theorem a14_4 : Closes C0 J w14_4 b14_4 h14_4 := unit_shut u14_4 ⟨a14_0, a14_1, a14_2, a14_3, trivial⟩
theorem a14_5 : Closes C0 J w14_5 b14_5 h14_5 := unit_shut u14_5 trivial
theorem a14_6 : Closes C0 J w14_6 b14_6 h14_6 := unit_shut u14_6 ⟨a14_5, trivial⟩
theorem a14_7 : Closes C0 J w14_7 b14_7 h14_7 := unit_shut u14_7 ⟨a14_4, a14_6, trivial⟩
theorem c14 : (⟨R14, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a14_7
theorem a15_0 : Closes C0 J w15_0 b15_0 h15_0 := unit_shut u15_0 trivial
theorem a15_1 : Closes C0 J w15_1 b15_1 h15_1 := unit_shut u15_1 trivial
theorem a15_2 : Closes C0 J w15_2 b15_2 h15_2 := unit_shut u15_2 trivial
theorem a15_3 : Closes C0 J w15_3 b15_3 h15_3 := unit_shut u15_3 ⟨a15_0, a15_1, a15_2, trivial⟩
theorem a15_4 : Closes C0 J w15_4 b15_4 h15_4 := unit_shut u15_4 trivial
theorem a15_5 : Closes C0 J w15_5 b15_5 h15_5 := unit_shut u15_5 trivial
theorem a15_6 : Closes C0 J w15_6 b15_6 h15_6 := unit_shut u15_6 ⟨a15_3, a15_4, a15_5, trivial⟩
theorem c15 : (⟨R15, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a15_6
theorem a16_0 : Closes C0 J w16_0 b16_0 h16_0 := unit_shut u16_0 trivial
theorem a16_1 : Closes C0 J w16_1 b16_1 h16_1 := unit_shut u16_1 ⟨a16_0, trivial⟩
theorem a16_2 : Closes C0 J w16_2 b16_2 h16_2 := unit_shut u16_2 ⟨a16_1, trivial⟩
theorem c16 : (⟨R16, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a16_2
theorem a17_0 : Closes C0 J w17_0 b17_0 h17_0 := unit_shut u17_0 trivial
theorem c17 : (⟨R17, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a17_0
def Q0 : List (List ℕ) := [R0, R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12, R13, R14, R15, R16, R17]
theorem q0 : Shuts J N C0 Q0 := .cons c0 (.cons c1 (.cons c2 (.cons c3 (.cons c4 (.cons c5 (.cons c6 (.cons c7 (.cons c8 (.cons c9 (.cons c10 (.cons c11 (.cons c12 (.cons c13 (.cons c14 (.cons c15 (.cons c16 (.cons c17 (.nil))))))))))))))))))
theorem search : Search J C00 N :=
  roots_ok (rh := 7) (R := Q0) tabOk_C00 (q0)
    (by decide +kernel) (by norm_num) (by norm_num) (by decide)
/-- **The hull of a minimizer of this class is one of the hulls of the list.** -/
theorem among (h07 : Known) : Among HH nH 0 1 := search_zero h07 search good rfl rfl (none9 h07)

end T28.Gen.C01
#print axioms T28.Gen.C01.among
