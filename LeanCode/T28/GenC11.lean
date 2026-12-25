import T28.GenRoot
import T28.GenUnit
import T28.GenZero
import T28.GenNone9
import T28.GenC11U0
import T28.GenC11U1
import T28.GenC11U2
import T28.GenC11U3
import T28.GenC11U4
import T28.GenC11U5
import T28.GenC11U6
import T28.GenC11U7
import T28.GenC11U8
import T28.GenC11U9
import T28.GenC11U10
import T28.GenC11U11
import T28.GenC11U12
import T28.GenC11U13
import T28.GenC11U14
import T28.GenC11U15
import T28.GenC11U16
import T28.GenC11U17
import T28.GenC11U18
import T28.GenC11U19
import T28.GenC11U20
import T28.GenC11U21
import T28.GenC11U22
import T28.GenC11U23
import T28.GenC11U24
import T28.GenC11U25
import T28.GenC11U26
import T28.GenC11U27
import T28.GenC11U28
import T28.GenC11U29
import T28.GenC11U30
import T28.GenC11U31
import T28.GenC11U32
import T28.GenC11U33
import T28.GenC11U34
import T28.GenC11U35
import T28.GenC11U36
import T28.GenC11U37
import T28.GenC11U38
import T28.GenC11U39
import T28.GenC11U40
import T28.GenC11U41
import T28.GenC11U42
import T28.GenC11U43
import T28.GenC11U44
import T28.GenC11U45
import T28.GenC11U46
import T28.GenC11U47
import T28.GenC11U48
import T28.GenC11U49
import T28.GenC11U50
import T28.GenC11U51
import T28.GenC11U52
import T28.GenC11U53
import T28.GenC11U54
import T28.GenC11U55
import T28.GenC11U56
import T28.GenC11U57
import T28.GenC11U58
import T28.GenC11U59
import T28.GenC11U60
import T28.GenC11U61
import T28.GenC11U62
import T28.GenC11U63
import T28.GenC11U64
import T28.GenC11U65
import T28.GenC11U66
import T28.GenC11U67
import T28.GenC11U68
import T28.GenC11U69
import T28.GenC11U70
import T28.GenC11U71
import T28.GenC11U72
import T28.GenC11U73
import T28.GenC11U74
import T28.GenC11U75
import T28.GenC11U76
import T28.GenC11U77
import T28.GenC11U78
import T28.GenC11U79
import T28.GenC11U80
import T28.GenC11U81
import T28.GenC11U82
import T28.GenC11U83
import T28.GenC11U84
import T28.GenC11U85
import T28.GenC11U86
import T28.GenC11U87
import T28.GenC11U88
import T28.GenC11U89
import T28.GenC11U90
import T28.GenC11U91
import T28.GenC11U92
import T28.GenC11U93
import T28.GenC11U94
import T28.GenC11U95
import T28.GenC11U96
import T28.GenC11U97
import T28.GenC11U98
import T28.GenC11U99
import T28.GenC11U100
import T28.GenC11U101
import T28.GenC11U102
import T28.GenC11U103

/-! # Class 11: the hull of a minimizer is excluded by the test with nine labels, or it is a hull of the list, or its mirror image -/

set_option maxRecDepth 100000
set_option Elab.async false
namespace T28.Gen.C11
open Hull27 Finset

theorem good : goodHulls HH nH 0 = true := by decide +kernel
theorem h28 : ∀ k, cn N k ≤ 28 := by
  intro k; unfold cn N; rcases k - 4 with _ | _ | _ | _ | _ <;> simp
theorem e0 : encB w0_30 (stV R0 (cn N)) = true := by decide +kernel
theorem a0_0 : Closes C0 J w0_0 b0_0 h0_0 := unit_shut u0_0 trivial
theorem a0_1 : Closes C0 J w0_1 b0_1 h0_1 := unit_shut u0_1 ⟨a0_0, trivial⟩
theorem a0_2 : Closes C0 J w0_2 b0_2 h0_2 := unit_shut u0_2 ⟨a0_1, trivial⟩
theorem a0_3 : Closes C0 J w0_3 b0_3 h0_3 := unit_shut u0_3 trivial
theorem a0_4 : Closes C0 J w0_4 b0_4 h0_4 := unit_shut u0_4 ⟨a0_3, trivial⟩
theorem a0_5 : Closes C0 J w0_5 b0_5 h0_5 := unit_shut u0_5 trivial
theorem a0_6 : Closes C0 J w0_6 b0_6 h0_6 := unit_shut u0_6 ⟨a0_5, trivial⟩
theorem a0_7 : Closes C0 J w0_7 b0_7 h0_7 := unit_shut u0_7 trivial
theorem a0_8 : Closes C0 J w0_8 b0_8 h0_8 := unit_shut u0_8 trivial
theorem a0_9 : Closes C0 J w0_9 b0_9 h0_9 := unit_shut u0_9 trivial
theorem a0_10 : Closes C0 J w0_10 b0_10 h0_10 := unit_shut u0_10 ⟨a0_2, a0_4, a0_6, a0_7, a0_8, a0_9, trivial⟩
theorem a0_11 : Closes C0 J w0_11 b0_11 h0_11 := unit_shut u0_11 trivial
theorem a0_12 : Closes C0 J w0_12 b0_12 h0_12 := unit_shut u0_12 trivial
theorem a0_13 : Closes C0 J w0_13 b0_13 h0_13 := unit_shut u0_13 ⟨a0_12, trivial⟩
theorem a0_14 : Closes C0 J w0_14 b0_14 h0_14 := unit_shut u0_14 trivial
theorem a0_15 : Closes C0 J w0_15 b0_15 h0_15 := unit_shut u0_15 ⟨a0_14, trivial⟩
theorem a0_16 : Closes C0 J w0_16 b0_16 h0_16 := unit_shut u0_16 trivial
theorem a0_17 : Closes C0 J w0_17 b0_17 h0_17 := unit_shut u0_17 trivial
theorem a0_18 : Closes C0 J w0_18 b0_18 h0_18 := unit_shut u0_18 ⟨a0_16, a0_17, trivial⟩
theorem a0_19 : Closes C0 J w0_19 b0_19 h0_19 := unit_shut u0_19 ⟨a0_11, a0_13, a0_15, a0_18, trivial⟩
theorem a0_20 : Closes C0 J w0_20 b0_20 h0_20 := unit_shut u0_20 trivial
theorem a0_21 : Closes C0 J w0_21 b0_21 h0_21 := unit_shut u0_21 trivial
theorem a0_22 : Closes C0 J w0_22 b0_22 h0_22 := unit_shut u0_22 trivial
theorem a0_23 : Closes C0 J w0_23 b0_23 h0_23 := unit_shut u0_23 trivial
theorem a0_24 : Closes C0 J w0_24 b0_24 h0_24 := unit_shut u0_24 ⟨a0_10, a0_19, a0_20, a0_21, a0_22, a0_23, trivial⟩
theorem a0_25 : Closes C0 J w0_25 b0_25 h0_25 := unit_shut u0_25 trivial
theorem a0_26 : Closes C0 J w0_26 b0_26 h0_26 := unit_shut u0_26 trivial
theorem a0_27 : Closes C0 J w0_27 b0_27 h0_27 := unit_shut u0_27 trivial
theorem a0_28 : Closes C0 J w0_28 b0_28 h0_28 := unit_shut u0_28 ⟨a0_24, a0_25, a0_26, a0_27, trivial⟩
theorem a0_29 : Closes C0 J w0_29 b0_29 h0_29 := unit_shut u0_29 ⟨a0_28, trivial⟩
theorem a0_30 : Closes C0 J w0_30 b0_30 h0_30 := unit_shut u0_30 ⟨a0_29, trivial⟩
theorem c0 : (⟨R0, C0⟩ : Stage).Closed J N := closed_shut e0 h28 a0_30
theorem a1_0 : Closes C0 J w1_0 b1_0 h1_0 := unit_shut u1_0 trivial
theorem a1_1 : Closes C0 J w1_1 b1_1 h1_1 := unit_shut u1_1 trivial
theorem a1_2 : Closes C0 J w1_2 b1_2 h1_2 := unit_shut u1_2 trivial
theorem a1_3 : Closes C0 J w1_3 b1_3 h1_3 := unit_shut u1_3 ⟨a1_2, trivial⟩
theorem a1_4 : Closes C0 J w1_4 b1_4 h1_4 := unit_shut u1_4 ⟨a1_0, a1_1, a1_3, trivial⟩
theorem a1_5 : Closes C0 J w1_5 b1_5 h1_5 := unit_shut u1_5 trivial
theorem a1_6 : Closes C0 J w1_6 b1_6 h1_6 := unit_shut u1_6 trivial
theorem a1_7 : Closes C0 J w1_7 b1_7 h1_7 := unit_shut u1_7 ⟨a1_5, a1_6, trivial⟩
theorem a1_8 : Closes C0 J w1_8 b1_8 h1_8 := unit_shut u1_8 trivial
theorem a1_9 : Closes C0 J w1_9 b1_9 h1_9 := unit_shut u1_9 trivial
theorem a1_10 : Closes C0 J w1_10 b1_10 h1_10 := unit_shut u1_10 ⟨a1_9, trivial⟩
theorem a1_11 : Closes C0 J w1_11 b1_11 h1_11 := unit_shut u1_11 ⟨a1_7, a1_8, a1_10, trivial⟩
theorem a1_12 : Closes C0 J w1_12 b1_12 h1_12 := unit_shut u1_12 ⟨a1_4, a1_11, trivial⟩
theorem a1_13 : Closes C0 J w1_13 b1_13 h1_13 := unit_shut u1_13 trivial
theorem a1_14 : Closes C0 J w1_14 b1_14 h1_14 := unit_shut u1_14 trivial
theorem a1_15 : Closes C0 J w1_15 b1_15 h1_15 := unit_shut u1_15 trivial
theorem a1_16 : Closes C0 J w1_16 b1_16 h1_16 := unit_shut u1_16 trivial
theorem a1_17 : Closes C0 J w1_17 b1_17 h1_17 := unit_shut u1_17 trivial
theorem a1_18 : Closes C0 J w1_18 b1_18 h1_18 := unit_shut u1_18 ⟨a1_12, a1_13, a1_14, a1_15, a1_16, a1_17, trivial⟩
theorem a1_19 : Closes C0 J w1_19 b1_19 h1_19 := unit_shut u1_19 trivial
theorem a1_20 : Closes C0 J w1_20 b1_20 h1_20 := unit_shut u1_20 trivial
theorem a1_21 : Closes C0 J w1_21 b1_21 h1_21 := unit_shut u1_21 ⟨a1_20, trivial⟩
theorem a1_22 : Closes C0 J w1_22 b1_22 h1_22 := unit_shut u1_22 trivial
theorem a1_23 : Closes C0 J w1_23 b1_23 h1_23 := unit_shut u1_23 trivial
theorem a1_24 : Closes C0 J w1_24 b1_24 h1_24 := unit_shut u1_24 ⟨a1_23, trivial⟩
theorem a1_25 : Closes C0 J w1_25 b1_25 h1_25 := unit_shut u1_25 ⟨a1_19, a1_21, a1_22, a1_24, trivial⟩
theorem a1_26 : Closes C0 J w1_26 b1_26 h1_26 := unit_shut u1_26 trivial
theorem a1_27 : Closes C0 J w1_27 b1_27 h1_27 := unit_shut u1_27 trivial
theorem a1_28 : Closes C0 J w1_28 b1_28 h1_28 := unit_shut u1_28 ⟨a1_26, a1_27, trivial⟩
theorem a1_29 : Closes C0 J w1_29 b1_29 h1_29 := unit_shut u1_29 trivial
theorem a1_30 : Closes C0 J w1_30 b1_30 h1_30 := unit_shut u1_30 trivial
theorem a1_31 : Closes C0 J w1_31 b1_31 h1_31 := unit_shut u1_31 ⟨a1_29, a1_30, trivial⟩
theorem a1_32 : Closes C0 J w1_32 b1_32 h1_32 := unit_shut u1_32 ⟨a1_25, a1_28, a1_31, trivial⟩
theorem a1_33 : Closes C0 J w1_33 b1_33 h1_33 := unit_shut u1_33 trivial
theorem a1_34 : Closes C0 J w1_34 b1_34 h1_34 := unit_shut u1_34 ⟨a1_33, trivial⟩
theorem a1_35 : Closes C0 J w1_35 b1_35 h1_35 := unit_shut u1_35 trivial
theorem a1_36 : Closes C0 J w1_36 b1_36 h1_36 := unit_shut u1_36 trivial
theorem a1_37 : Closes C0 J w1_37 b1_37 h1_37 := unit_shut u1_37 ⟨a1_32, a1_34, a1_35, a1_36, trivial⟩
theorem a1_38 : Closes C0 J w1_38 b1_38 h1_38 := unit_shut u1_38 trivial
theorem a1_39 : Closes C0 J w1_39 b1_39 h1_39 := unit_shut u1_39 trivial
theorem a1_40 : Closes C0 J w1_40 b1_40 h1_40 := unit_shut u1_40 trivial
theorem a1_41 : Closes C0 J w1_41 b1_41 h1_41 := unit_shut u1_41 trivial
theorem a1_42 : Closes C0 J w1_42 b1_42 h1_42 := unit_shut u1_42 ⟨a1_39, a1_40, a1_41, trivial⟩
theorem a1_43 : Closes C0 J w1_43 b1_43 h1_43 := unit_shut u1_43 ⟨a1_18, a1_37, a1_38, a1_42, trivial⟩
theorem a1_44 : Closes C0 J w1_44 b1_44 h1_44 := unit_shut u1_44 ⟨a1_43, trivial⟩
theorem c1 : (⟨R1, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a1_44
theorem a2_0 : Closes C0 J w2_0 b2_0 h2_0 := unit_shut u2_0 trivial
theorem a2_1 : Closes C0 J w2_1 b2_1 h2_1 := unit_shut u2_1 trivial
theorem a2_2 : Closes C0 J w2_2 b2_2 h2_2 := unit_shut u2_2 ⟨a2_0, a2_1, trivial⟩
theorem a2_3 : Closes C0 J w2_3 b2_3 h2_3 := unit_shut u2_3 trivial
theorem a2_4 : Closes C0 J w2_4 b2_4 h2_4 := unit_shut u2_4 ⟨a2_3, trivial⟩
theorem a2_5 : Closes C0 J w2_5 b2_5 h2_5 := unit_shut u2_5 trivial
theorem a2_6 : Closes C0 J w2_6 b2_6 h2_6 := unit_shut u2_6 ⟨a2_2, a2_4, a2_5, trivial⟩
theorem a2_7 : Closes C0 J w2_7 b2_7 h2_7 := unit_shut u2_7 trivial
theorem a2_8 : Closes C0 J w2_8 b2_8 h2_8 := unit_shut u2_8 trivial
theorem a2_9 : Closes C0 J w2_9 b2_9 h2_9 := unit_shut u2_9 trivial
theorem a2_10 : Closes C0 J w2_10 b2_10 h2_10 := unit_shut u2_10 trivial
theorem a2_11 : Closes C0 J w2_11 b2_11 h2_11 := unit_shut u2_11 trivial
theorem a2_12 : Closes C0 J w2_12 b2_12 h2_12 := unit_shut u2_12 ⟨a2_9, a2_10, a2_11, trivial⟩
theorem a2_13 : Closes C0 J w2_13 b2_13 h2_13 := unit_shut u2_13 trivial
theorem a2_14 : Closes C0 J w2_14 b2_14 h2_14 := unit_shut u2_14 trivial
theorem a2_15 : Closes C0 J w2_15 b2_15 h2_15 := unit_shut u2_15 trivial
theorem a2_16 : Closes C0 J w2_16 b2_16 h2_16 := unit_shut u2_16 ⟨a2_13, a2_14, a2_15, trivial⟩
theorem a2_17 : Closes C0 J w2_17 b2_17 h2_17 := unit_shut u2_17 trivial
theorem a2_18 : Closes C0 J w2_18 b2_18 h2_18 := unit_shut u2_18 trivial
theorem a2_19 : Closes C0 J w2_19 b2_19 h2_19 := unit_shut u2_19 ⟨a2_6, a2_7, a2_8, a2_12, a2_16, a2_17, a2_18, trivial⟩
theorem a2_20 : Closes C0 J w2_20 b2_20 h2_20 := unit_shut u2_20 trivial
theorem a2_21 : Closes C0 J w2_21 b2_21 h2_21 := unit_shut u2_21 trivial
theorem a2_22 : Closes C0 J w2_22 b2_22 h2_22 := unit_shut u2_22 trivial
theorem a2_23 : Closes C0 J w2_23 b2_23 h2_23 := unit_shut u2_23 trivial
theorem a2_24 : Closes C0 J w2_24 b2_24 h2_24 := unit_shut u2_24 trivial
theorem a2_25 : Closes C0 J w2_25 b2_25 h2_25 := unit_shut u2_25 trivial
theorem a2_26 : Closes C0 J w2_26 b2_26 h2_26 := unit_shut u2_26 trivial
theorem a2_27 : Closes C0 J w2_27 b2_27 h2_27 := unit_shut u2_27 ⟨a2_24, a2_25, a2_26, trivial⟩
theorem a2_28 : Closes C0 J w2_28 b2_28 h2_28 := unit_shut u2_28 ⟨a2_20, a2_21, a2_22, a2_23, a2_27, trivial⟩
theorem a2_29 : Closes C0 J w2_29 b2_29 h2_29 := unit_shut u2_29 trivial
theorem a2_30 : Closes C0 J w2_30 b2_30 h2_30 := unit_shut u2_30 trivial
theorem a2_31 : Closes C0 J w2_31 b2_31 h2_31 := unit_shut u2_31 trivial
theorem a2_32 : Closes C0 J w2_32 b2_32 h2_32 := unit_shut u2_32 trivial
theorem a2_33 : Closes C0 J w2_33 b2_33 h2_33 := unit_shut u2_33 trivial
theorem a2_34 : Closes C0 J w2_34 b2_34 h2_34 := unit_shut u2_34 ⟨a2_31, a2_32, a2_33, trivial⟩
theorem a2_35 : Closes C0 J w2_35 b2_35 h2_35 := unit_shut u2_35 trivial
theorem a2_36 : Closes C0 J w2_36 b2_36 h2_36 := unit_shut u2_36 ⟨a2_35, trivial⟩
theorem a2_37 : Closes C0 J w2_37 b2_37 h2_37 := unit_shut u2_37 ⟨a2_34, a2_36, trivial⟩
theorem a2_38 : Closes C0 J w2_38 b2_38 h2_38 := unit_shut u2_38 trivial
theorem a2_39 : Closes C0 J w2_39 b2_39 h2_39 := unit_shut u2_39 trivial
theorem a2_40 : Closes C0 J w2_40 b2_40 h2_40 := unit_shut u2_40 ⟨a2_38, a2_39, trivial⟩
theorem a2_41 : Closes C0 J w2_41 b2_41 h2_41 := unit_shut u2_41 trivial
theorem a2_42 : Closes C0 J w2_42 b2_42 h2_42 := unit_shut u2_42 ⟨a2_41, trivial⟩
theorem a2_43 : Closes C0 J w2_43 b2_43 h2_43 := unit_shut u2_43 trivial
theorem a2_44 : Closes C0 J w2_44 b2_44 h2_44 := unit_shut u2_44 trivial
theorem a2_45 : Closes C0 J w2_45 b2_45 h2_45 := unit_shut u2_45 trivial
theorem a2_46 : Closes C0 J w2_46 b2_46 h2_46 := unit_shut u2_46 trivial
theorem a2_47 : Closes C0 J w2_47 b2_47 h2_47 := unit_shut u2_47 ⟨a2_46, trivial⟩
theorem a2_48 : Closes C0 J w2_48 b2_48 h2_48 := unit_shut u2_48 ⟨a2_19, a2_28, a2_29, a2_30, a2_37, a2_40, a2_42, a2_43, a2_44, a2_45, a2_47, trivial⟩
theorem a2_49 : Closes C0 J w2_49 b2_49 h2_49 := unit_shut u2_49 ⟨a2_48, trivial⟩
theorem c2 : (⟨R2, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a2_49
theorem a3_0 : Closes C0 J w3_0 b3_0 h3_0 := unit_shut u3_0 trivial
theorem a3_1 : Closes C0 J w3_1 b3_1 h3_1 := unit_shut u3_1 trivial
theorem a3_2 : Closes C0 J w3_2 b3_2 h3_2 := unit_shut u3_2 ⟨a3_1, trivial⟩
theorem a3_3 : Closes C0 J w3_3 b3_3 h3_3 := unit_shut u3_3 trivial
theorem a3_4 : Closes C0 J w3_4 b3_4 h3_4 := unit_shut u3_4 trivial
theorem a3_5 : Closes C0 J w3_5 b3_5 h3_5 := unit_shut u3_5 trivial
theorem a3_6 : Closes C0 J w3_6 b3_6 h3_6 := unit_shut u3_6 ⟨a3_3, a3_4, a3_5, trivial⟩
theorem a3_7 : Closes C0 J w3_7 b3_7 h3_7 := unit_shut u3_7 ⟨a3_0, a3_2, a3_6, trivial⟩
theorem a3_8 : Closes C0 J w3_8 b3_8 h3_8 := unit_shut u3_8 trivial
theorem a3_9 : Closes C0 J w3_9 b3_9 h3_9 := unit_shut u3_9 trivial
theorem a3_10 : Closes C0 J w3_10 b3_10 h3_10 := unit_shut u3_10 ⟨a3_7, a3_8, a3_9, trivial⟩
theorem a3_11 : Closes C0 J w3_11 b3_11 h3_11 := unit_shut u3_11 trivial
theorem a3_12 : Closes C0 J w3_12 b3_12 h3_12 := unit_shut u3_12 trivial
theorem a3_13 : Closes C0 J w3_13 b3_13 h3_13 := unit_shut u3_13 trivial
theorem a3_14 : Closes C0 J w3_14 b3_14 h3_14 := unit_shut u3_14 ⟨a3_11, a3_12, a3_13, trivial⟩
theorem a3_15 : Closes C0 J w3_15 b3_15 h3_15 := unit_shut u3_15 trivial
theorem a3_16 : Closes C0 J w3_16 b3_16 h3_16 := unit_shut u3_16 trivial
theorem a3_17 : Closes C0 J w3_17 b3_17 h3_17 := unit_shut u3_17 trivial
theorem a3_18 : Closes C0 J w3_18 b3_18 h3_18 := unit_shut u3_18 ⟨a3_15, a3_16, a3_17, trivial⟩
theorem a3_19 : Closes C0 J w3_19 b3_19 h3_19 := unit_shut u3_19 trivial
theorem a3_20 : Closes C0 J w3_20 b3_20 h3_20 := unit_shut u3_20 trivial
theorem a3_21 : Closes C0 J w3_21 b3_21 h3_21 := unit_shut u3_21 trivial
theorem a3_22 : Closes C0 J w3_22 b3_22 h3_22 := unit_shut u3_22 ⟨a3_21, trivial⟩
theorem a3_23 : Closes C0 J w3_23 b3_23 h3_23 := unit_shut u3_23 trivial
theorem a3_24 : Closes C0 J w3_24 b3_24 h3_24 := unit_shut u3_24 trivial
theorem a3_25 : Closes C0 J w3_25 b3_25 h3_25 := unit_shut u3_25 ⟨a3_22, a3_23, a3_24, trivial⟩
theorem a3_26 : Closes C0 J w3_26 b3_26 h3_26 := unit_shut u3_26 trivial
theorem a3_27 : Closes C0 J w3_27 b3_27 h3_27 := unit_shut u3_27 ⟨a3_26, trivial⟩
theorem a3_28 : Closes C0 J w3_28 b3_28 h3_28 := unit_shut u3_28 trivial
theorem a3_29 : Closes C0 J w3_29 b3_29 h3_29 := unit_shut u3_29 trivial
theorem a3_30 : Closes C0 J w3_30 b3_30 h3_30 := unit_shut u3_30 ⟨a3_25, a3_27, a3_28, a3_29, trivial⟩
theorem a3_31 : Closes C0 J w3_31 b3_31 h3_31 := unit_shut u3_31 trivial
theorem a3_32 : Closes C0 J w3_32 b3_32 h3_32 := unit_shut u3_32 trivial
theorem a3_33 : Closes C0 J w3_33 b3_33 h3_33 := unit_shut u3_33 trivial
theorem a3_34 : Closes C0 J w3_34 b3_34 h3_34 := unit_shut u3_34 ⟨a3_31, a3_32, a3_33, trivial⟩
theorem a3_35 : Closes C0 J w3_35 b3_35 h3_35 := unit_shut u3_35 trivial
theorem a3_36 : Closes C0 J w3_36 b3_36 h3_36 := unit_shut u3_36 ⟨a3_35, trivial⟩
theorem a3_37 : Closes C0 J w3_37 b3_37 h3_37 := unit_shut u3_37 ⟨a3_34, a3_36, trivial⟩
theorem a3_38 : Closes C0 J w3_38 b3_38 h3_38 := unit_shut u3_38 ⟨a3_10, a3_14, a3_18, a3_19, a3_20, a3_30, a3_37, trivial⟩
theorem a3_39 : Closes C0 J w3_39 b3_39 h3_39 := unit_shut u3_39 trivial
theorem a3_40 : Closes C0 J w3_40 b3_40 h3_40 := unit_shut u3_40 trivial
theorem a3_41 : Closes C0 J w3_41 b3_41 h3_41 := unit_shut u3_41 ⟨a3_39, a3_40, trivial⟩
theorem a3_42 : Closes C0 J w3_42 b3_42 h3_42 := unit_shut u3_42 trivial
theorem a3_43 : Closes C0 J w3_43 b3_43 h3_43 := unit_shut u3_43 trivial
theorem a3_44 : Closes C0 J w3_44 b3_44 h3_44 := unit_shut u3_44 trivial
theorem a3_45 : Closes C0 J w3_45 b3_45 h3_45 := unit_shut u3_45 trivial
theorem a3_46 : Closes C0 J w3_46 b3_46 h3_46 := unit_shut u3_46 trivial
theorem a3_47 : Closes C0 J w3_47 b3_47 h3_47 := unit_shut u3_47 ⟨a3_43, a3_44, a3_45, a3_46, trivial⟩
theorem a3_48 : Closes C0 J w3_48 b3_48 h3_48 := unit_shut u3_48 ⟨a3_38, a3_41, a3_42, a3_47, trivial⟩
theorem a3_49 : Closes C0 J w3_49 b3_49 h3_49 := unit_shut u3_49 ⟨a3_48, trivial⟩
theorem c3 : (⟨R3, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a3_49
theorem a4_0 : Closes C0 J w4_0 b4_0 h4_0 := unit_shut u4_0 trivial
theorem a4_1 : Closes C0 J w4_1 b4_1 h4_1 := unit_shut u4_1 trivial
theorem a4_2 : Closes C0 J w4_2 b4_2 h4_2 := unit_shut u4_2 trivial
theorem a4_3 : Closes C0 J w4_3 b4_3 h4_3 := unit_shut u4_3 ⟨a4_0, a4_1, a4_2, trivial⟩
theorem a4_4 : Closes C0 J w4_4 b4_4 h4_4 := unit_shut u4_4 trivial
theorem a4_5 : Closes C0 J w4_5 b4_5 h4_5 := unit_shut u4_5 trivial
theorem a4_6 : Closes C0 J w4_6 b4_6 h4_6 := unit_shut u4_6 trivial
theorem a4_7 : Closes C0 J w4_7 b4_7 h4_7 := unit_shut u4_7 ⟨a4_4, a4_5, a4_6, trivial⟩
theorem a4_8 : Closes C0 J w4_8 b4_8 h4_8 := unit_shut u4_8 trivial
theorem a4_9 : Closes C0 J w4_9 b4_9 h4_9 := unit_shut u4_9 trivial
theorem a4_10 : Closes C0 J w4_10 b4_10 h4_10 := unit_shut u4_10 ⟨a4_3, a4_7, a4_8, a4_9, trivial⟩
theorem a4_11 : Closes C0 J w4_11 b4_11 h4_11 := unit_shut u4_11 trivial
theorem a4_12 : Closes C0 J w4_12 b4_12 h4_12 := unit_shut u4_12 trivial
theorem a4_13 : Closes C0 J w4_13 b4_13 h4_13 := unit_shut u4_13 trivial
theorem a4_14 : Closes C0 J w4_14 b4_14 h4_14 := unit_shut u4_14 trivial
theorem a4_15 : Closes C0 J w4_15 b4_15 h4_15 := unit_shut u4_15 ⟨a4_11, a4_12, a4_13, a4_14, trivial⟩
theorem a4_16 : Closes C0 J w4_16 b4_16 h4_16 := unit_shut u4_16 trivial
theorem a4_17 : Closes C0 J w4_17 b4_17 h4_17 := unit_shut u4_17 trivial
theorem a4_18 : Closes C0 J w4_18 b4_18 h4_18 := unit_shut u4_18 trivial
theorem a4_19 : Closes C0 J w4_19 b4_19 h4_19 := unit_shut u4_19 ⟨a4_16, a4_17, a4_18, trivial⟩
theorem a4_20 : Closes C0 J w4_20 b4_20 h4_20 := unit_shut u4_20 trivial
theorem a4_21 : Closes C0 J w4_21 b4_21 h4_21 := unit_shut u4_21 trivial
theorem a4_22 : Closes C0 J w4_22 b4_22 h4_22 := unit_shut u4_22 trivial
theorem a4_23 : Closes C0 J w4_23 b4_23 h4_23 := unit_shut u4_23 trivial
theorem a4_24 : Closes C0 J w4_24 b4_24 h4_24 := unit_shut u4_24 trivial
theorem a4_25 : Closes C0 J w4_25 b4_25 h4_25 := unit_shut u4_25 trivial
theorem a4_26 : Closes C0 J w4_26 b4_26 h4_26 := unit_shut u4_26 ⟨a4_22, a4_23, a4_24, a4_25, trivial⟩
theorem a4_27 : Closes C0 J w4_27 b4_27 h4_27 := unit_shut u4_27 trivial
theorem a4_28 : Closes C0 J w4_28 b4_28 h4_28 := unit_shut u4_28 trivial
theorem a4_29 : Closes C0 J w4_29 b4_29 h4_29 := unit_shut u4_29 trivial
theorem a4_30 : Closes C0 J w4_30 b4_30 h4_30 := unit_shut u4_30 ⟨a4_26, a4_27, a4_28, a4_29, trivial⟩
theorem a4_31 : Closes C0 J w4_31 b4_31 h4_31 := unit_shut u4_31 trivial
theorem a4_32 : Closes C0 J w4_32 b4_32 h4_32 := unit_shut u4_32 trivial
theorem a4_33 : Closes C0 J w4_33 b4_33 h4_33 := unit_shut u4_33 trivial
theorem a4_34 : Closes C0 J w4_34 b4_34 h4_34 := unit_shut u4_34 trivial
theorem a4_35 : Closes C0 J w4_35 b4_35 h4_35 := unit_shut u4_35 ⟨a4_31, a4_32, a4_33, a4_34, trivial⟩
theorem a4_36 : Closes C0 J w4_36 b4_36 h4_36 := unit_shut u4_36 ⟨a4_10, a4_15, a4_19, a4_20, a4_21, a4_30, a4_35, trivial⟩
theorem a4_37 : Closes C0 J w4_37 b4_37 h4_37 := unit_shut u4_37 trivial
theorem a4_38 : Closes C0 J w4_38 b4_38 h4_38 := unit_shut u4_38 trivial
theorem a4_39 : Closes C0 J w4_39 b4_39 h4_39 := unit_shut u4_39 trivial
theorem a4_40 : Closes C0 J w4_40 b4_40 h4_40 := unit_shut u4_40 ⟨a4_37, a4_38, a4_39, trivial⟩
theorem a4_41 : Closes C0 J w4_41 b4_41 h4_41 := unit_shut u4_41 trivial
theorem a4_42 : Closes C0 J w4_42 b4_42 h4_42 := unit_shut u4_42 trivial
theorem a4_43 : Closes C0 J w4_43 b4_43 h4_43 := unit_shut u4_43 trivial
theorem a4_44 : Closes C0 J w4_44 b4_44 h4_44 := unit_shut u4_44 trivial
theorem a4_45 : Closes C0 J w4_45 b4_45 h4_45 := unit_shut u4_45 ⟨a4_36, a4_40, a4_41, a4_42, a4_43, a4_44, trivial⟩
theorem c4 : (⟨R4, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a4_45
theorem a5_0 : Closes C0 J w5_0 b5_0 h5_0 := unit_shut u5_0 trivial
theorem a5_1 : Closes C0 J w5_1 b5_1 h5_1 := unit_shut u5_1 trivial
theorem a5_2 : Closes C0 J w5_2 b5_2 h5_2 := unit_shut u5_2 ⟨a5_1, trivial⟩
theorem a5_3 : Closes C0 J w5_3 b5_3 h5_3 := unit_shut u5_3 ⟨a5_0, a5_2, trivial⟩
theorem a5_4 : Closes C0 J w5_4 b5_4 h5_4 := unit_shut u5_4 trivial
theorem a5_5 : Closes C0 J w5_5 b5_5 h5_5 := unit_shut u5_5 trivial
theorem a5_6 : Closes C0 J w5_6 b5_6 h5_6 := unit_shut u5_6 trivial
theorem a5_7 : Closes C0 J w5_7 b5_7 h5_7 := unit_shut u5_7 trivial
theorem a5_8 : Closes C0 J w5_8 b5_8 h5_8 := unit_shut u5_8 ⟨a5_4, a5_5, a5_6, a5_7, trivial⟩
theorem a5_9 : Closes C0 J w5_9 b5_9 h5_9 := unit_shut u5_9 trivial
theorem a5_10 : Closes C0 J w5_10 b5_10 h5_10 := unit_shut u5_10 trivial
theorem a5_11 : Closes C0 J w5_11 b5_11 h5_11 := unit_shut u5_11 ⟨a5_9, a5_10, trivial⟩
theorem a5_12 : Closes C0 J w5_12 b5_12 h5_12 := unit_shut u5_12 trivial
theorem a5_13 : Closes C0 J w5_13 b5_13 h5_13 := unit_shut u5_13 ⟨a5_12, trivial⟩
theorem a5_14 : Closes C0 J w5_14 b5_14 h5_14 := unit_shut u5_14 trivial
theorem a5_15 : Closes C0 J w5_15 b5_15 h5_15 := unit_shut u5_15 trivial
theorem a5_16 : Closes C0 J w5_16 b5_16 h5_16 := unit_shut u5_16 trivial
theorem a5_17 : Closes C0 J w5_17 b5_17 h5_17 := unit_shut u5_17 ⟨a5_14, a5_15, a5_16, trivial⟩
theorem a5_18 : Closes C0 J w5_18 b5_18 h5_18 := unit_shut u5_18 ⟨a5_11, a5_13, a5_17, trivial⟩
theorem a5_19 : Closes C0 J w5_19 b5_19 h5_19 := unit_shut u5_19 trivial
theorem a5_20 : Closes C0 J w5_20 b5_20 h5_20 := unit_shut u5_20 ⟨a5_3, a5_8, a5_18, a5_19, trivial⟩
theorem a5_21 : Closes C0 J w5_21 b5_21 h5_21 := unit_shut u5_21 trivial
theorem a5_22 : Closes C0 J w5_22 b5_22 h5_22 := unit_shut u5_22 trivial
theorem a5_23 : Closes C0 J w5_23 b5_23 h5_23 := unit_shut u5_23 trivial
theorem a5_24 : Closes C0 J w5_24 b5_24 h5_24 := unit_shut u5_24 ⟨a5_21, a5_22, a5_23, trivial⟩
theorem a5_25 : Closes C0 J w5_25 b5_25 h5_25 := unit_shut u5_25 trivial
theorem a5_26 : Closes C0 J w5_26 b5_26 h5_26 := unit_shut u5_26 ⟨a5_25, trivial⟩
theorem a5_27 : Closes C0 J w5_27 b5_27 h5_27 := unit_shut u5_27 trivial
theorem a5_28 : Closes C0 J w5_28 b5_28 h5_28 := unit_shut u5_28 ⟨a5_26, a5_27, trivial⟩
theorem a5_29 : Closes C0 J w5_29 b5_29 h5_29 := unit_shut u5_29 trivial
theorem a5_30 : Closes C0 J w5_30 b5_30 h5_30 := unit_shut u5_30 trivial
theorem a5_31 : Closes C0 J w5_31 b5_31 h5_31 := unit_shut u5_31 trivial
theorem a5_32 : Closes C0 J w5_32 b5_32 h5_32 := unit_shut u5_32 ⟨a5_29, a5_30, a5_31, trivial⟩
theorem a5_33 : Closes C0 J w5_33 b5_33 h5_33 := unit_shut u5_33 trivial
theorem a5_34 : Closes C0 J w5_34 b5_34 h5_34 := unit_shut u5_34 ⟨a5_33, trivial⟩
theorem a5_35 : Closes C0 J w5_35 b5_35 h5_35 := unit_shut u5_35 trivial
theorem a5_36 : Closes C0 J w5_36 b5_36 h5_36 := unit_shut u5_36 ⟨a5_20, a5_24, a5_28, a5_32, a5_34, a5_35, trivial⟩
theorem a5_37 : Closes C0 J w5_37 b5_37 h5_37 := unit_shut u5_37 trivial
theorem a5_38 : Closes C0 J w5_38 b5_38 h5_38 := unit_shut u5_38 trivial
theorem a5_39 : Closes C0 J w5_39 b5_39 h5_39 := unit_shut u5_39 trivial
theorem a5_40 : Closes C0 J w5_40 b5_40 h5_40 := unit_shut u5_40 trivial
theorem a5_41 : Closes C0 J w5_41 b5_41 h5_41 := unit_shut u5_41 trivial
theorem a5_42 : Closes C0 J w5_42 b5_42 h5_42 := unit_shut u5_42 trivial
theorem a5_43 : Closes C0 J w5_43 b5_43 h5_43 := unit_shut u5_43 trivial
theorem a5_44 : Closes C0 J w5_44 b5_44 h5_44 := unit_shut u5_44 trivial
theorem a5_45 : Closes C0 J w5_45 b5_45 h5_45 := unit_shut u5_45 trivial
theorem a5_46 : Closes C0 J w5_46 b5_46 h5_46 := unit_shut u5_46 ⟨a5_36, a5_37, a5_38, a5_39, a5_40, a5_41, a5_42, a5_43, a5_44, a5_45, trivial⟩
theorem a5_47 : Closes C0 J w5_47 b5_47 h5_47 := unit_shut u5_47 ⟨a5_46, trivial⟩
theorem c5 : (⟨R5, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a5_47
theorem a6_0 : Closes C0 J w6_0 b6_0 h6_0 := unit_shut u6_0 trivial
theorem a6_1 : Closes C0 J w6_1 b6_1 h6_1 := unit_shut u6_1 trivial
theorem a6_2 : Closes C0 J w6_2 b6_2 h6_2 := unit_shut u6_2 trivial
theorem a6_3 : Closes C0 J w6_3 b6_3 h6_3 := unit_shut u6_3 trivial
theorem a6_4 : Closes C0 J w6_4 b6_4 h6_4 := unit_shut u6_4 ⟨a6_0, a6_1, a6_2, a6_3, trivial⟩
theorem a6_5 : Closes C0 J w6_5 b6_5 h6_5 := unit_shut u6_5 trivial
theorem a6_6 : Closes C0 J w6_6 b6_6 h6_6 := unit_shut u6_6 trivial
theorem a6_7 : Closes C0 J w6_7 b6_7 h6_7 := unit_shut u6_7 trivial
theorem a6_8 : Closes C0 J w6_8 b6_8 h6_8 := unit_shut u6_8 ⟨a6_5, a6_6, a6_7, trivial⟩
theorem a6_9 : Closes C0 J w6_9 b6_9 h6_9 := unit_shut u6_9 ⟨a6_8, trivial⟩
theorem a6_10 : Closes C0 J w6_10 b6_10 h6_10 := unit_shut u6_10 trivial
theorem a6_11 : Closes C0 J w6_11 b6_11 h6_11 := unit_shut u6_11 trivial
theorem a6_12 : Closes C0 J w6_12 b6_12 h6_12 := unit_shut u6_12 ⟨a6_10, a6_11, trivial⟩
theorem a6_13 : Closes C0 J w6_13 b6_13 h6_13 := unit_shut u6_13 trivial
theorem a6_14 : Closes C0 J w6_14 b6_14 h6_14 := unit_shut u6_14 ⟨a6_13, trivial⟩
theorem a6_15 : Closes C0 J w6_15 b6_15 h6_15 := unit_shut u6_15 trivial
theorem a6_16 : Closes C0 J w6_16 b6_16 h6_16 := unit_shut u6_16 trivial
theorem a6_17 : Closes C0 J w6_17 b6_17 h6_17 := unit_shut u6_17 ⟨a6_15, a6_16, trivial⟩
theorem a6_18 : Closes C0 J w6_18 b6_18 h6_18 := unit_shut u6_18 trivial
theorem a6_19 : Closes C0 J w6_19 b6_19 h6_19 := unit_shut u6_19 ⟨a6_12, a6_14, a6_17, a6_18, trivial⟩
theorem a6_20 : Closes C0 J w6_20 b6_20 h6_20 := unit_shut u6_20 trivial
theorem a6_21 : Closes C0 J w6_21 b6_21 h6_21 := unit_shut u6_21 trivial
theorem a6_22 : Closes C0 J w6_22 b6_22 h6_22 := unit_shut u6_22 trivial
theorem a6_23 : Closes C0 J w6_23 b6_23 h6_23 := unit_shut u6_23 trivial
theorem a6_24 : Closes C0 J w6_24 b6_24 h6_24 := unit_shut u6_24 trivial
theorem a6_25 : Closes C0 J w6_25 b6_25 h6_25 := unit_shut u6_25 ⟨a6_21, a6_22, a6_23, a6_24, trivial⟩
theorem a6_26 : Closes C0 J w6_26 b6_26 h6_26 := unit_shut u6_26 ⟨a6_25, trivial⟩
theorem a6_27 : Closes C0 J w6_27 b6_27 h6_27 := unit_shut u6_27 trivial
theorem a6_28 : Closes C0 J w6_28 b6_28 h6_28 := unit_shut u6_28 ⟨a6_27, trivial⟩
theorem a6_29 : Closes C0 J w6_29 b6_29 h6_29 := unit_shut u6_29 trivial
theorem a6_30 : Closes C0 J w6_30 b6_30 h6_30 := unit_shut u6_30 ⟨a6_28, a6_29, trivial⟩
theorem a6_31 : Closes C0 J w6_31 b6_31 h6_31 := unit_shut u6_31 trivial
theorem a6_32 : Closes C0 J w6_32 b6_32 h6_32 := unit_shut u6_32 trivial
theorem a6_33 : Closes C0 J w6_33 b6_33 h6_33 := unit_shut u6_33 ⟨a6_31, a6_32, trivial⟩
theorem a6_34 : Closes C0 J w6_34 b6_34 h6_34 := unit_shut u6_34 trivial
theorem a6_35 : Closes C0 J w6_35 b6_35 h6_35 := unit_shut u6_35 trivial
theorem a6_36 : Closes C0 J w6_36 b6_36 h6_36 := unit_shut u6_36 ⟨a6_33, a6_34, a6_35, trivial⟩
theorem a6_37 : Closes C0 J w6_37 b6_37 h6_37 := unit_shut u6_37 trivial
theorem a6_38 : Closes C0 J w6_38 b6_38 h6_38 := unit_shut u6_38 trivial
theorem a6_39 : Closes C0 J w6_39 b6_39 h6_39 := unit_shut u6_39 ⟨a6_38, trivial⟩
theorem a6_40 : Closes C0 J w6_40 b6_40 h6_40 := unit_shut u6_40 trivial
theorem a6_41 : Closes C0 J w6_41 b6_41 h6_41 := unit_shut u6_41 ⟨a6_40, trivial⟩
theorem a6_42 : Closes C0 J w6_42 b6_42 h6_42 := unit_shut u6_42 trivial
theorem a6_43 : Closes C0 J w6_43 b6_43 h6_43 := unit_shut u6_43 ⟨a6_4, a6_9, a6_19, a6_20, a6_26, a6_30, a6_36, a6_37, a6_39, a6_41, a6_42, trivial⟩
theorem a6_44 : Closes C0 J w6_44 b6_44 h6_44 := unit_shut u6_44 ⟨a6_43, trivial⟩
theorem c6 : (⟨R6, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a6_44
theorem a7_0 : Closes C0 J w7_0 b7_0 h7_0 := unit_shut u7_0 trivial
theorem a7_1 : Closes C0 J w7_1 b7_1 h7_1 := unit_shut u7_1 ⟨a7_0, trivial⟩
theorem a7_2 : Closes C0 J w7_2 b7_2 h7_2 := unit_shut u7_2 trivial
theorem a7_3 : Closes C0 J w7_3 b7_3 h7_3 := unit_shut u7_3 trivial
theorem a7_4 : Closes C0 J w7_4 b7_4 h7_4 := unit_shut u7_4 ⟨a7_1, a7_2, a7_3, trivial⟩
theorem a7_5 : Closes C0 J w7_5 b7_5 h7_5 := unit_shut u7_5 trivial
theorem a7_6 : Closes C0 J w7_6 b7_6 h7_6 := unit_shut u7_6 trivial
theorem a7_7 : Closes C0 J w7_7 b7_7 h7_7 := unit_shut u7_7 trivial
theorem a7_8 : Closes C0 J w7_8 b7_8 h7_8 := unit_shut u7_8 ⟨a7_5, a7_6, a7_7, trivial⟩
theorem a7_9 : Closes C0 J w7_9 b7_9 h7_9 := unit_shut u7_9 trivial
theorem a7_10 : Closes C0 J w7_10 b7_10 h7_10 := unit_shut u7_10 trivial
theorem a7_11 : Closes C0 J w7_11 b7_11 h7_11 := unit_shut u7_11 ⟨a7_4, a7_8, a7_9, a7_10, trivial⟩
theorem a7_12 : Closes C0 J w7_12 b7_12 h7_12 := unit_shut u7_12 trivial
theorem a7_13 : Closes C0 J w7_13 b7_13 h7_13 := unit_shut u7_13 trivial
theorem a7_14 : Closes C0 J w7_14 b7_14 h7_14 := unit_shut u7_14 trivial
theorem a7_15 : Closes C0 J w7_15 b7_15 h7_15 := unit_shut u7_15 ⟨a7_14, trivial⟩
theorem a7_16 : Closes C0 J w7_16 b7_16 h7_16 := unit_shut u7_16 trivial
theorem a7_17 : Closes C0 J w7_17 b7_17 h7_17 := unit_shut u7_17 trivial
theorem a7_18 : Closes C0 J w7_18 b7_18 h7_18 := unit_shut u7_18 trivial
theorem a7_19 : Closes C0 J w7_19 b7_19 h7_19 := unit_shut u7_19 ⟨a7_12, a7_13, a7_15, a7_16, a7_17, a7_18, trivial⟩
theorem a7_20 : Closes C0 J w7_20 b7_20 h7_20 := unit_shut u7_20 trivial
theorem a7_21 : Closes C0 J w7_21 b7_21 h7_21 := unit_shut u7_21 trivial
theorem a7_22 : Closes C0 J w7_22 b7_22 h7_22 := unit_shut u7_22 trivial
theorem a7_23 : Closes C0 J w7_23 b7_23 h7_23 := unit_shut u7_23 trivial
theorem a7_24 : Closes C0 J w7_24 b7_24 h7_24 := unit_shut u7_24 trivial
theorem a7_25 : Closes C0 J w7_25 b7_25 h7_25 := unit_shut u7_25 trivial
theorem a7_26 : Closes C0 J w7_26 b7_26 h7_26 := unit_shut u7_26 trivial
theorem a7_27 : Closes C0 J w7_27 b7_27 h7_27 := unit_shut u7_27 trivial
theorem a7_28 : Closes C0 J w7_28 b7_28 h7_28 := unit_shut u7_28 ⟨a7_25, a7_26, a7_27, trivial⟩
theorem a7_29 : Closes C0 J w7_29 b7_29 h7_29 := unit_shut u7_29 trivial
theorem a7_30 : Closes C0 J w7_30 b7_30 h7_30 := unit_shut u7_30 trivial
theorem a7_31 : Closes C0 J w7_31 b7_31 h7_31 := unit_shut u7_31 ⟨a7_29, a7_30, trivial⟩
theorem a7_32 : Closes C0 J w7_32 b7_32 h7_32 := unit_shut u7_32 ⟨a7_28, a7_31, trivial⟩
theorem a7_33 : Closes C0 J w7_33 b7_33 h7_33 := unit_shut u7_33 trivial
theorem a7_34 : Closes C0 J w7_34 b7_34 h7_34 := unit_shut u7_34 trivial
theorem a7_35 : Closes C0 J w7_35 b7_35 h7_35 := unit_shut u7_35 trivial
theorem a7_36 : Closes C0 J w7_36 b7_36 h7_36 := unit_shut u7_36 ⟨a7_35, trivial⟩
theorem a7_37 : Closes C0 J w7_37 b7_37 h7_37 := unit_shut u7_37 ⟨a7_33, a7_34, a7_36, trivial⟩
theorem a7_38 : Closes C0 J w7_38 b7_38 h7_38 := unit_shut u7_38 trivial
theorem a7_39 : Closes C0 J w7_39 b7_39 h7_39 := unit_shut u7_39 trivial
theorem a7_40 : Closes C0 J w7_40 b7_40 h7_40 := unit_shut u7_40 ⟨a7_39, trivial⟩
theorem a7_41 : Closes C0 J w7_41 b7_41 h7_41 := unit_shut u7_41 trivial
theorem a7_42 : Closes C0 J w7_42 b7_42 h7_42 := unit_shut u7_42 ⟨a7_11, a7_19, a7_20, a7_21, a7_22, a7_23, a7_24, a7_32, a7_37, a7_38, a7_40, a7_41, trivial⟩
theorem a7_43 : Closes C0 J w7_43 b7_43 h7_43 := unit_shut u7_43 ⟨a7_42, trivial⟩
theorem c7 : (⟨R7, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a7_43
theorem a8_0 : Closes C0 J w8_0 b8_0 h8_0 := unit_shut u8_0 trivial
theorem a8_1 : Closes C0 J w8_1 b8_1 h8_1 := unit_shut u8_1 trivial
theorem a8_2 : Closes C0 J w8_2 b8_2 h8_2 := unit_shut u8_2 trivial
theorem a8_3 : Closes C0 J w8_3 b8_3 h8_3 := unit_shut u8_3 ⟨a8_2, trivial⟩
theorem a8_4 : Closes C0 J w8_4 b8_4 h8_4 := unit_shut u8_4 trivial
theorem a8_5 : Closes C0 J w8_5 b8_5 h8_5 := unit_shut u8_5 trivial
theorem a8_6 : Closes C0 J w8_6 b8_6 h8_6 := unit_shut u8_6 trivial
theorem a8_7 : Closes C0 J w8_7 b8_7 h8_7 := unit_shut u8_7 ⟨a8_0, a8_1, a8_3, a8_4, a8_5, a8_6, trivial⟩
theorem a8_8 : Closes C0 J w8_8 b8_8 h8_8 := unit_shut u8_8 trivial
theorem a8_9 : Closes C0 J w8_9 b8_9 h8_9 := unit_shut u8_9 trivial
theorem a8_10 : Closes C0 J w8_10 b8_10 h8_10 := unit_shut u8_10 trivial
theorem a8_11 : Closes C0 J w8_11 b8_11 h8_11 := unit_shut u8_11 trivial
theorem a8_12 : Closes C0 J w8_12 b8_12 h8_12 := unit_shut u8_12 trivial
theorem a8_13 : Closes C0 J w8_13 b8_13 h8_13 := unit_shut u8_13 ⟨a8_10, a8_11, a8_12, trivial⟩
theorem a8_14 : Closes C0 J w8_14 b8_14 h8_14 := unit_shut u8_14 trivial
theorem a8_15 : Closes C0 J w8_15 b8_15 h8_15 := unit_shut u8_15 ⟨a8_14, trivial⟩
theorem a8_16 : Closes C0 J w8_16 b8_16 h8_16 := unit_shut u8_16 ⟨a8_13, a8_15, trivial⟩
theorem a8_17 : Closes C0 J w8_17 b8_17 h8_17 := unit_shut u8_17 trivial
theorem a8_18 : Closes C0 J w8_18 b8_18 h8_18 := unit_shut u8_18 trivial
theorem a8_19 : Closes C0 J w8_19 b8_19 h8_19 := unit_shut u8_19 trivial
theorem a8_20 : Closes C0 J w8_20 b8_20 h8_20 := unit_shut u8_20 ⟨a8_17, a8_18, a8_19, trivial⟩
theorem a8_21 : Closes C0 J w8_21 b8_21 h8_21 := unit_shut u8_21 trivial
theorem a8_22 : Closes C0 J w8_22 b8_22 h8_22 := unit_shut u8_22 ⟨a8_21, trivial⟩
theorem a8_23 : Closes C0 J w8_23 b8_23 h8_23 := unit_shut u8_23 trivial
theorem a8_24 : Closes C0 J w8_24 b8_24 h8_24 := unit_shut u8_24 ⟨a8_23, trivial⟩
theorem a8_25 : Closes C0 J w8_25 b8_25 h8_25 := unit_shut u8_25 ⟨a8_24, trivial⟩
theorem a8_26 : Closes C0 J w8_26 b8_26 h8_26 := unit_shut u8_26 ⟨a8_7, a8_8, a8_9, a8_16, a8_20, a8_22, a8_25, trivial⟩
theorem a8_27 : Closes C0 J w8_27 b8_27 h8_27 := unit_shut u8_27 trivial
theorem a8_28 : Closes C0 J w8_28 b8_28 h8_28 := unit_shut u8_28 ⟨a8_27, trivial⟩
theorem a8_29 : Closes C0 J w8_29 b8_29 h8_29 := unit_shut u8_29 trivial
theorem a8_30 : Closes C0 J w8_30 b8_30 h8_30 := unit_shut u8_30 ⟨a8_29, trivial⟩
theorem a8_31 : Closes C0 J w8_31 b8_31 h8_31 := unit_shut u8_31 ⟨a8_26, a8_28, a8_30, trivial⟩
theorem c8 : (⟨R8, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a8_31
theorem a9_0 : Closes C0 J w9_0 b9_0 h9_0 := unit_shut u9_0 trivial
theorem a9_1 : Closes C0 J w9_1 b9_1 h9_1 := unit_shut u9_1 trivial
theorem a9_2 : Closes C0 J w9_2 b9_2 h9_2 := unit_shut u9_2 trivial
theorem a9_3 : Closes C0 J w9_3 b9_3 h9_3 := unit_shut u9_3 ⟨a9_0, a9_1, a9_2, trivial⟩
theorem a9_4 : Closes C0 J w9_4 b9_4 h9_4 := unit_shut u9_4 ⟨a9_3, trivial⟩
theorem a9_5 : Closes C0 J w9_5 b9_5 h9_5 := unit_shut u9_5 trivial
theorem a9_6 : Closes C0 J w9_6 b9_6 h9_6 := unit_shut u9_6 trivial
theorem a9_7 : Closes C0 J w9_7 b9_7 h9_7 := unit_shut u9_7 trivial
theorem a9_8 : Closes C0 J w9_8 b9_8 h9_8 := unit_shut u9_8 trivial
theorem a9_9 : Closes C0 J w9_9 b9_9 h9_9 := unit_shut u9_9 trivial
theorem a9_10 : Closes C0 J w9_10 b9_10 h9_10 := unit_shut u9_10 trivial
theorem a9_11 : Closes C0 J w9_11 b9_11 h9_11 := unit_shut u9_11 ⟨a9_8, a9_9, a9_10, trivial⟩
theorem a9_12 : Closes C0 J w9_12 b9_12 h9_12 := unit_shut u9_12 trivial
theorem a9_13 : Closes C0 J w9_13 b9_13 h9_13 := unit_shut u9_13 ⟨a9_11, a9_12, trivial⟩
theorem a9_14 : Closes C0 J w9_14 b9_14 h9_14 := unit_shut u9_14 trivial
theorem a9_15 : Closes C0 J w9_15 b9_15 h9_15 := unit_shut u9_15 trivial
theorem a9_16 : Closes C0 J w9_16 b9_16 h9_16 := unit_shut u9_16 trivial
theorem a9_17 : Closes C0 J w9_17 b9_17 h9_17 := unit_shut u9_17 trivial
theorem a9_18 : Closes C0 J w9_18 b9_18 h9_18 := unit_shut u9_18 ⟨a9_15, a9_16, a9_17, trivial⟩
theorem a9_19 : Closes C0 J w9_19 b9_19 h9_19 := unit_shut u9_19 trivial
theorem a9_20 : Closes C0 J w9_20 b9_20 h9_20 := unit_shut u9_20 ⟨a9_19, trivial⟩
theorem a9_21 : Closes C0 J w9_21 b9_21 h9_21 := unit_shut u9_21 ⟨a9_18, a9_20, trivial⟩
theorem a9_22 : Closes C0 J w9_22 b9_22 h9_22 := unit_shut u9_22 trivial
theorem a9_23 : Closes C0 J w9_23 b9_23 h9_23 := unit_shut u9_23 ⟨a9_22, trivial⟩
theorem a9_24 : Closes C0 J w9_24 b9_24 h9_24 := unit_shut u9_24 ⟨a9_4, a9_5, a9_6, a9_7, a9_13, a9_14, a9_21, a9_23, trivial⟩
theorem a9_25 : Closes C0 J w9_25 b9_25 h9_25 := unit_shut u9_25 trivial
theorem a9_26 : Closes C0 J w9_26 b9_26 h9_26 := unit_shut u9_26 trivial
theorem a9_27 : Closes C0 J w9_27 b9_27 h9_27 := unit_shut u9_27 ⟨a9_26, trivial⟩
theorem a9_28 : Closes C0 J w9_28 b9_28 h9_28 := unit_shut u9_28 ⟨a9_24, a9_25, a9_27, trivial⟩
theorem a9_29 : Closes C0 J w9_29 b9_29 h9_29 := unit_shut u9_29 ⟨a9_28, trivial⟩
theorem c9 : (⟨R9, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a9_29
theorem a10_0 : Closes C0 J w10_0 b10_0 h10_0 := unit_shut u10_0 trivial
theorem a10_1 : Closes C0 J w10_1 b10_1 h10_1 := unit_shut u10_1 ⟨a10_0, trivial⟩
theorem a10_2 : Closes C0 J w10_2 b10_2 h10_2 := unit_shut u10_2 trivial
theorem a10_3 : Closes C0 J w10_3 b10_3 h10_3 := unit_shut u10_3 ⟨a10_2, trivial⟩
theorem a10_4 : Closes C0 J w10_4 b10_4 h10_4 := unit_shut u10_4 trivial
theorem a10_5 : Closes C0 J w10_5 b10_5 h10_5 := unit_shut u10_5 trivial
theorem a10_6 : Closes C0 J w10_6 b10_6 h10_6 := unit_shut u10_6 trivial
theorem a10_7 : Closes C0 J w10_7 b10_7 h10_7 := unit_shut u10_7 trivial
theorem a10_8 : Closes C0 J w10_8 b10_8 h10_8 := unit_shut u10_8 ⟨a10_6, a10_7, trivial⟩
theorem a10_9 : Closes C0 J w10_9 b10_9 h10_9 := unit_shut u10_9 trivial
theorem a10_10 : Closes C0 J w10_10 b10_10 h10_10 := unit_shut u10_10 ⟨a10_8, a10_9, trivial⟩
theorem a10_11 : Closes C0 J w10_11 b10_11 h10_11 := unit_shut u10_11 trivial
theorem a10_12 : Closes C0 J w10_12 b10_12 h10_12 := unit_shut u10_12 trivial
theorem a10_13 : Closes C0 J w10_13 b10_13 h10_13 := unit_shut u10_13 trivial
theorem a10_14 : Closes C0 J w10_14 b10_14 h10_14 := unit_shut u10_14 trivial
theorem a10_15 : Closes C0 J w10_15 b10_15 h10_15 := unit_shut u10_15 ⟨a10_12, a10_13, a10_14, trivial⟩
theorem a10_16 : Closes C0 J w10_16 b10_16 h10_16 := unit_shut u10_16 ⟨a10_15, trivial⟩
theorem a10_17 : Closes C0 J w10_17 b10_17 h10_17 := unit_shut u10_17 trivial
theorem a10_18 : Closes C0 J w10_18 b10_18 h10_18 := unit_shut u10_18 trivial
theorem a10_19 : Closes C0 J w10_19 b10_19 h10_19 := unit_shut u10_19 ⟨a10_17, a10_18, trivial⟩
theorem a10_20 : Closes C0 J w10_20 b10_20 h10_20 := unit_shut u10_20 ⟨a10_1, a10_3, a10_4, a10_5, a10_10, a10_11, a10_16, a10_19, trivial⟩
theorem a10_21 : Closes C0 J w10_21 b10_21 h10_21 := unit_shut u10_21 trivial
theorem a10_22 : Closes C0 J w10_22 b10_22 h10_22 := unit_shut u10_22 ⟨a10_21, trivial⟩
theorem a10_23 : Closes C0 J w10_23 b10_23 h10_23 := unit_shut u10_23 trivial
theorem a10_24 : Closes C0 J w10_24 b10_24 h10_24 := unit_shut u10_24 trivial
theorem a10_25 : Closes C0 J w10_25 b10_25 h10_25 := unit_shut u10_25 ⟨a10_24, trivial⟩
theorem a10_26 : Closes C0 J w10_26 b10_26 h10_26 := unit_shut u10_26 ⟨a10_23, a10_25, trivial⟩
theorem a10_27 : Closes C0 J w10_27 b10_27 h10_27 := unit_shut u10_27 trivial
theorem a10_28 : Closes C0 J w10_28 b10_28 h10_28 := unit_shut u10_28 ⟨a10_27, trivial⟩
theorem a10_29 : Closes C0 J w10_29 b10_29 h10_29 := unit_shut u10_29 ⟨a10_26, a10_28, trivial⟩
theorem a10_30 : Closes C0 J w10_30 b10_30 h10_30 := unit_shut u10_30 trivial
theorem a10_31 : Closes C0 J w10_31 b10_31 h10_31 := unit_shut u10_31 ⟨a10_30, trivial⟩
theorem a10_32 : Closes C0 J w10_32 b10_32 h10_32 := unit_shut u10_32 trivial
theorem a10_33 : Closes C0 J w10_33 b10_33 h10_33 := unit_shut u10_33 ⟨a10_29, a10_31, a10_32, trivial⟩
theorem a10_34 : Closes C0 J w10_34 b10_34 h10_34 := unit_shut u10_34 trivial
theorem a10_35 : Closes C0 J w10_35 b10_35 h10_35 := unit_shut u10_35 trivial
theorem a10_36 : Closes C0 J w10_36 b10_36 h10_36 := unit_shut u10_36 ⟨a10_34, a10_35, trivial⟩
theorem a10_37 : Closes C0 J w10_37 b10_37 h10_37 := unit_shut u10_37 trivial
theorem a10_38 : Closes C0 J w10_38 b10_38 h10_38 := unit_shut u10_38 ⟨a10_37, trivial⟩
theorem a10_39 : Closes C0 J w10_39 b10_39 h10_39 := unit_shut u10_39 trivial
theorem a10_40 : Closes C0 J w10_40 b10_40 h10_40 := unit_shut u10_40 ⟨a10_39, trivial⟩
theorem a10_41 : Closes C0 J w10_41 b10_41 h10_41 := unit_shut u10_41 trivial
theorem a10_42 : Closes C0 J w10_42 b10_42 h10_42 := unit_shut u10_42 ⟨a10_41, trivial⟩
theorem a10_43 : Closes C0 J w10_43 b10_43 h10_43 := unit_shut u10_43 ⟨a10_36, a10_38, a10_40, a10_42, trivial⟩
theorem a10_44 : Closes C0 J w10_44 b10_44 h10_44 := unit_shut u10_44 trivial
theorem a10_45 : Closes C0 J w10_45 b10_45 h10_45 := unit_shut u10_45 ⟨a10_44, trivial⟩
theorem a10_46 : Closes C0 J w10_46 b10_46 h10_46 := unit_shut u10_46 ⟨a10_45, trivial⟩
theorem a10_47 : Closes C0 J w10_47 b10_47 h10_47 := unit_shut u10_47 trivial
theorem a10_48 : Closes C0 J w10_48 b10_48 h10_48 := unit_shut u10_48 ⟨a10_47, trivial⟩
theorem a10_49 : Closes C0 J w10_49 b10_49 h10_49 := unit_shut u10_49 trivial
theorem a10_50 : Closes C0 J w10_50 b10_50 h10_50 := unit_shut u10_50 ⟨a10_49, trivial⟩
theorem a10_51 : Closes C0 J w10_51 b10_51 h10_51 := unit_shut u10_51 ⟨a10_20, a10_22, a10_33, a10_43, a10_46, a10_48, a10_50, trivial⟩
theorem a10_52 : Closes C0 J w10_52 b10_52 h10_52 := unit_shut u10_52 ⟨a10_51, trivial⟩
theorem c10 : (⟨R10, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a10_52
theorem a11_0 : Closes C0 J w11_0 b11_0 h11_0 := unit_shut u11_0 trivial
theorem a11_1 : Closes C0 J w11_1 b11_1 h11_1 := unit_shut u11_1 trivial
theorem a11_2 : Closes C0 J w11_2 b11_2 h11_2 := unit_shut u11_2 ⟨a11_0, a11_1, trivial⟩
theorem a11_3 : Closes C0 J w11_3 b11_3 h11_3 := unit_shut u11_3 trivial
theorem a11_4 : Closes C0 J w11_4 b11_4 h11_4 := unit_shut u11_4 ⟨a11_3, trivial⟩
theorem a11_5 : Closes C0 J w11_5 b11_5 h11_5 := unit_shut u11_5 trivial
theorem a11_6 : Closes C0 J w11_6 b11_6 h11_6 := unit_shut u11_6 trivial
theorem a11_7 : Closes C0 J w11_7 b11_7 h11_7 := unit_shut u11_7 ⟨a11_5, a11_6, trivial⟩
theorem a11_8 : Closes C0 J w11_8 b11_8 h11_8 := unit_shut u11_8 trivial
theorem a11_9 : Closes C0 J w11_9 b11_9 h11_9 := unit_shut u11_9 ⟨a11_2, a11_4, a11_7, a11_8, trivial⟩
theorem a11_10 : Closes C0 J w11_10 b11_10 h11_10 := unit_shut u11_10 trivial
theorem a11_11 : Closes C0 J w11_11 b11_11 h11_11 := unit_shut u11_11 trivial
theorem a11_12 : Closes C0 J w11_12 b11_12 h11_12 := unit_shut u11_12 ⟨a11_10, a11_11, trivial⟩
theorem a11_13 : Closes C0 J w11_13 b11_13 h11_13 := unit_shut u11_13 trivial
theorem a11_14 : Closes C0 J w11_14 b11_14 h11_14 := unit_shut u11_14 trivial
theorem a11_15 : Closes C0 J w11_15 b11_15 h11_15 := unit_shut u11_15 ⟨a11_12, a11_13, a11_14, trivial⟩
theorem a11_16 : Closes C0 J w11_16 b11_16 h11_16 := unit_shut u11_16 trivial
theorem a11_17 : Closes C0 J w11_17 b11_17 h11_17 := unit_shut u11_17 trivial
theorem a11_18 : Closes C0 J w11_18 b11_18 h11_18 := unit_shut u11_18 trivial
theorem a11_19 : Closes C0 J w11_19 b11_19 h11_19 := unit_shut u11_19 ⟨a11_16, a11_17, a11_18, trivial⟩
theorem a11_20 : Closes C0 J w11_20 b11_20 h11_20 := unit_shut u11_20 trivial
theorem a11_21 : Closes C0 J w11_21 b11_21 h11_21 := unit_shut u11_21 ⟨a11_19, a11_20, trivial⟩
theorem a11_22 : Closes C0 J w11_22 b11_22 h11_22 := unit_shut u11_22 trivial
theorem a11_23 : Closes C0 J w11_23 b11_23 h11_23 := unit_shut u11_23 ⟨a11_22, trivial⟩
theorem a11_24 : Closes C0 J w11_24 b11_24 h11_24 := unit_shut u11_24 ⟨a11_9, a11_15, a11_21, a11_23, trivial⟩
theorem a11_25 : Closes C0 J w11_25 b11_25 h11_25 := unit_shut u11_25 trivial
theorem a11_26 : Closes C0 J w11_26 b11_26 h11_26 := unit_shut u11_26 trivial
theorem a11_27 : Closes C0 J w11_27 b11_27 h11_27 := unit_shut u11_27 ⟨a11_24, a11_25, a11_26, trivial⟩
theorem a11_28 : Closes C0 J w11_28 b11_28 h11_28 := unit_shut u11_28 ⟨a11_27, trivial⟩
theorem c11 : (⟨R11, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a11_28
theorem a12_0 : Closes C0 J w12_0 b12_0 h12_0 := unit_shut u12_0 trivial
theorem a12_1 : Closes C0 J w12_1 b12_1 h12_1 := unit_shut u12_1 ⟨a12_0, trivial⟩
theorem a12_2 : Closes C0 J w12_2 b12_2 h12_2 := unit_shut u12_2 trivial
theorem a12_3 : Closes C0 J w12_3 b12_3 h12_3 := unit_shut u12_3 ⟨a12_1, a12_2, trivial⟩
theorem a12_4 : Closes C0 J w12_4 b12_4 h12_4 := unit_shut u12_4 trivial
theorem a12_5 : Closes C0 J w12_5 b12_5 h12_5 := unit_shut u12_5 ⟨a12_4, trivial⟩
theorem a12_6 : Closes C0 J w12_6 b12_6 h12_6 := unit_shut u12_6 trivial
theorem a12_7 : Closes C0 J w12_7 b12_7 h12_7 := unit_shut u12_7 ⟨a12_6, trivial⟩
theorem a12_8 : Closes C0 J w12_8 b12_8 h12_8 := unit_shut u12_8 ⟨a12_7, trivial⟩
theorem a12_9 : Closes C0 J w12_9 b12_9 h12_9 := unit_shut u12_9 trivial
theorem a12_10 : Closes C0 J w12_10 b12_10 h12_10 := unit_shut u12_10 ⟨a12_9, trivial⟩
theorem a12_11 : Closes C0 J w12_11 b12_11 h12_11 := unit_shut u12_11 trivial
theorem a12_12 : Closes C0 J w12_12 b12_12 h12_12 := unit_shut u12_12 trivial
theorem a12_13 : Closes C0 J w12_13 b12_13 h12_13 := unit_shut u12_13 ⟨a12_3, a12_5, a12_8, a12_10, a12_11, a12_12, trivial⟩
theorem a12_14 : Closes C0 J w12_14 b12_14 h12_14 := unit_shut u12_14 ⟨a12_13, trivial⟩
theorem a12_15 : Closes C0 J w12_15 b12_15 h12_15 := unit_shut u12_15 ⟨a12_14, trivial⟩
theorem c12 : (⟨R12, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a12_15
theorem a13_0 : Closes C0 J w13_0 b13_0 h13_0 := unit_shut u13_0 trivial
theorem a13_1 : Closes C0 J w13_1 b13_1 h13_1 := unit_shut u13_1 trivial
theorem a13_2 : Closes C0 J w13_2 b13_2 h13_2 := unit_shut u13_2 ⟨a13_0, a13_1, trivial⟩
theorem a13_3 : Closes C0 J w13_3 b13_3 h13_3 := unit_shut u13_3 trivial
theorem a13_4 : Closes C0 J w13_4 b13_4 h13_4 := unit_shut u13_4 trivial
theorem a13_5 : Closes C0 J w13_5 b13_5 h13_5 := unit_shut u13_5 ⟨a13_2, a13_3, a13_4, trivial⟩
theorem a13_6 : Closes C0 J w13_6 b13_6 h13_6 := unit_shut u13_6 trivial
theorem a13_7 : Closes C0 J w13_7 b13_7 h13_7 := unit_shut u13_7 ⟨a13_6, trivial⟩
theorem a13_8 : Closes C0 J w13_8 b13_8 h13_8 := unit_shut u13_8 trivial
theorem a13_9 : Closes C0 J w13_9 b13_9 h13_9 := unit_shut u13_9 trivial
theorem a13_10 : Closes C0 J w13_10 b13_10 h13_10 := unit_shut u13_10 trivial
theorem a13_11 : Closes C0 J w13_11 b13_11 h13_11 := unit_shut u13_11 trivial
theorem a13_12 : Closes C0 J w13_12 b13_12 h13_12 := unit_shut u13_12 ⟨a13_10, a13_11, trivial⟩
theorem a13_13 : Closes C0 J w13_13 b13_13 h13_13 := unit_shut u13_13 trivial
theorem a13_14 : Closes C0 J w13_14 b13_14 h13_14 := unit_shut u13_14 trivial
theorem a13_15 : Closes C0 J w13_15 b13_15 h13_15 := unit_shut u13_15 ⟨a13_5, a13_7, a13_8, a13_9, a13_12, a13_13, a13_14, trivial⟩
theorem a13_16 : Closes C0 J w13_16 b13_16 h13_16 := unit_shut u13_16 trivial
theorem a13_17 : Closes C0 J w13_17 b13_17 h13_17 := unit_shut u13_17 ⟨a13_16, trivial⟩
theorem a13_18 : Closes C0 J w13_18 b13_18 h13_18 := unit_shut u13_18 trivial
theorem a13_19 : Closes C0 J w13_19 b13_19 h13_19 := unit_shut u13_19 trivial
theorem a13_20 : Closes C0 J w13_20 b13_20 h13_20 := unit_shut u13_20 ⟨a13_17, a13_18, a13_19, trivial⟩
theorem a13_21 : Closes C0 J w13_21 b13_21 h13_21 := unit_shut u13_21 trivial
theorem a13_22 : Closes C0 J w13_22 b13_22 h13_22 := unit_shut u13_22 ⟨a13_15, a13_20, a13_21, trivial⟩
theorem a13_23 : Closes C0 J w13_23 b13_23 h13_23 := unit_shut u13_23 ⟨a13_22, trivial⟩
theorem c13 : (⟨R13, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a13_23
theorem a14_0 : Closes C0 J w14_0 b14_0 h14_0 := unit_shut u14_0 trivial
theorem a14_1 : Closes C0 J w14_1 b14_1 h14_1 := unit_shut u14_1 ⟨a14_0, trivial⟩
theorem a14_2 : Closes C0 J w14_2 b14_2 h14_2 := unit_shut u14_2 trivial
theorem a14_3 : Closes C0 J w14_3 b14_3 h14_3 := unit_shut u14_3 trivial
theorem a14_4 : Closes C0 J w14_4 b14_4 h14_4 := unit_shut u14_4 ⟨a14_3, trivial⟩
theorem a14_5 : Closes C0 J w14_5 b14_5 h14_5 := unit_shut u14_5 trivial
theorem a14_6 : Closes C0 J w14_6 b14_6 h14_6 := unit_shut u14_6 ⟨a14_5, trivial⟩
theorem a14_7 : Closes C0 J w14_7 b14_7 h14_7 := unit_shut u14_7 trivial
theorem a14_8 : Closes C0 J w14_8 b14_8 h14_8 := unit_shut u14_8 ⟨a14_7, trivial⟩
theorem a14_9 : Closes C0 J w14_9 b14_9 h14_9 := unit_shut u14_9 ⟨a14_1, a14_2, a14_4, a14_6, a14_8, trivial⟩
theorem a14_10 : Closes C0 J w14_10 b14_10 h14_10 := unit_shut u14_10 trivial
theorem a14_11 : Closes C0 J w14_11 b14_11 h14_11 := unit_shut u14_11 ⟨a14_10, trivial⟩
theorem a14_12 : Closes C0 J w14_12 b14_12 h14_12 := unit_shut u14_12 ⟨a14_11, trivial⟩
theorem a14_13 : Closes C0 J w14_13 b14_13 h14_13 := unit_shut u14_13 ⟨a14_9, a14_12, trivial⟩
theorem c14 : (⟨R14, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a14_13
theorem a15_0 : Closes C0 J w15_0 b15_0 h15_0 := unit_shut u15_0 trivial
theorem a15_1 : Closes C0 J w15_1 b15_1 h15_1 := unit_shut u15_1 trivial
theorem a15_2 : Closes C0 J w15_2 b15_2 h15_2 := unit_shut u15_2 ⟨a15_0, a15_1, trivial⟩
theorem a15_3 : Closes C0 J w15_3 b15_3 h15_3 := unit_shut u15_3 trivial
theorem a15_4 : Closes C0 J w15_4 b15_4 h15_4 := unit_shut u15_4 trivial
theorem a15_5 : Closes C0 J w15_5 b15_5 h15_5 := unit_shut u15_5 ⟨a15_2, a15_3, a15_4, trivial⟩
theorem a15_6 : Closes C0 J w15_6 b15_6 h15_6 := unit_shut u15_6 trivial
theorem a15_7 : Closes C0 J w15_7 b15_7 h15_7 := unit_shut u15_7 ⟨a15_6, trivial⟩
theorem a15_8 : Closes C0 J w15_8 b15_8 h15_8 := unit_shut u15_8 trivial
theorem a15_9 : Closes C0 J w15_9 b15_9 h15_9 := unit_shut u15_9 ⟨a15_8, trivial⟩
theorem a15_10 : Closes C0 J w15_10 b15_10 h15_10 := unit_shut u15_10 ⟨a15_5, a15_7, a15_9, trivial⟩
theorem a15_11 : Closes C0 J w15_11 b15_11 h15_11 := unit_shut u15_11 ⟨a15_10, trivial⟩
theorem c15 : (⟨R15, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a15_11
theorem a16_0 : Closes C0 J w16_0 b16_0 h16_0 := unit_shut u16_0 trivial
theorem a16_1 : Closes C0 J w16_1 b16_1 h16_1 := unit_shut u16_1 ⟨a16_0, trivial⟩
theorem a16_2 : Closes C0 J w16_2 b16_2 h16_2 := unit_shut u16_2 trivial
theorem a16_3 : Closes C0 J w16_3 b16_3 h16_3 := unit_shut u16_3 ⟨a16_1, a16_2, trivial⟩
theorem a16_4 : Closes C0 J w16_4 b16_4 h16_4 := unit_shut u16_4 ⟨a16_3, trivial⟩
theorem c16 : (⟨R16, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a16_4
theorem a17_0 : Closes C0 J w17_0 b17_0 h17_0 := unit_shut u17_0 trivial
theorem a17_1 : Closes C0 J w17_1 b17_1 h17_1 := unit_shut u17_1 ⟨a17_0, trivial⟩
theorem c17 : (⟨R17, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a17_1
theorem a18_0 : Closes C0 J w18_0 b18_0 h18_0 := unit_shut u18_0 trivial
theorem a18_1 : Closes C0 J w18_1 b18_1 h18_1 := unit_shut u18_1 trivial
theorem a18_2 : Closes C0 J w18_2 b18_2 h18_2 := unit_shut u18_2 trivial
theorem a18_3 : Closes C0 J w18_3 b18_3 h18_3 := unit_shut u18_3 trivial
theorem a18_4 : Closes C0 J w18_4 b18_4 h18_4 := unit_shut u18_4 trivial
theorem a18_5 : Closes C0 J w18_5 b18_5 h18_5 := unit_shut u18_5 ⟨a18_4, trivial⟩
theorem a18_6 : Closes C0 J w18_6 b18_6 h18_6 := unit_shut u18_6 trivial
theorem a18_7 : Closes C0 J w18_7 b18_7 h18_7 := unit_shut u18_7 trivial
theorem a18_8 : Closes C0 J w18_8 b18_8 h18_8 := unit_shut u18_8 trivial
theorem a18_9 : Closes C0 J w18_9 b18_9 h18_9 := unit_shut u18_9 trivial
theorem a18_10 : Closes C0 J w18_10 b18_10 h18_10 := unit_shut u18_10 trivial
theorem a18_11 : Closes C0 J w18_11 b18_11 h18_11 := unit_shut u18_11 ⟨a18_10, trivial⟩
theorem a18_12 : Closes C0 J w18_12 b18_12 h18_12 := unit_shut u18_12 trivial
theorem a18_13 : Closes C0 J w18_13 b18_13 h18_13 := unit_shut u18_13 trivial
theorem a18_14 : Closes C0 J w18_14 b18_14 h18_14 := unit_shut u18_14 trivial
theorem a18_15 : Closes C0 J w18_15 b18_15 h18_15 := unit_shut u18_15 ⟨a18_12, a18_13, a18_14, trivial⟩
theorem a18_16 : Closes C0 J w18_16 b18_16 h18_16 := unit_shut u18_16 trivial
theorem a18_17 : Closes C0 J w18_17 b18_17 h18_17 := unit_shut u18_17 trivial
theorem a18_18 : Closes C0 J w18_18 b18_18 h18_18 := unit_shut u18_18 trivial
theorem a18_19 : Closes C0 J w18_19 b18_19 h18_19 := unit_shut u18_19 trivial
theorem a18_20 : Closes C0 J w18_20 b18_20 h18_20 := unit_shut u18_20 trivial
theorem a18_21 : Closes C0 J w18_21 b18_21 h18_21 := unit_shut u18_21 trivial
theorem a18_22 : Closes C0 J w18_22 b18_22 h18_22 := unit_shut u18_22 trivial
theorem a18_23 : Closes C0 J w18_23 b18_23 h18_23 := unit_shut u18_23 ⟨a18_20, a18_21, a18_22, trivial⟩
theorem a18_24 : Closes C0 J w18_24 b18_24 h18_24 := unit_shut u18_24 trivial
theorem a18_25 : Closes C0 J w18_25 b18_25 h18_25 := unit_shut u18_25 trivial
theorem a18_26 : Closes C0 J w18_26 b18_26 h18_26 := unit_shut u18_26 trivial
theorem a18_27 : Closes C0 J w18_27 b18_27 h18_27 := unit_shut u18_27 trivial
theorem a18_28 : Closes C0 J w18_28 b18_28 h18_28 := unit_shut u18_28 ⟨a18_16, a18_17, a18_18, a18_19, a18_23, a18_24, a18_25, a18_26, a18_27, trivial⟩
theorem a18_29 : Closes C0 J w18_29 b18_29 h18_29 := unit_shut u18_29 ⟨a18_0, a18_1, a18_2, a18_3, a18_5, a18_6, a18_7, a18_8, a18_9, a18_11, a18_15, a18_28, trivial⟩
theorem c18 : (⟨R18, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a18_29
theorem a19_0 : Closes C0 J w19_0 b19_0 h19_0 := unit_shut u19_0 trivial
theorem a19_1 : Closes C0 J w19_1 b19_1 h19_1 := unit_shut u19_1 trivial
theorem a19_2 : Closes C0 J w19_2 b19_2 h19_2 := unit_shut u19_2 trivial
theorem a19_3 : Closes C0 J w19_3 b19_3 h19_3 := unit_shut u19_3 trivial
theorem a19_4 : Closes C0 J w19_4 b19_4 h19_4 := unit_shut u19_4 ⟨a19_2, a19_3, trivial⟩
theorem a19_5 : Closes C0 J w19_5 b19_5 h19_5 := unit_shut u19_5 trivial
theorem a19_6 : Closes C0 J w19_6 b19_6 h19_6 := unit_shut u19_6 trivial
theorem a19_7 : Closes C0 J w19_7 b19_7 h19_7 := unit_shut u19_7 ⟨a19_5, a19_6, trivial⟩
theorem a19_8 : Closes C0 J w19_8 b19_8 h19_8 := unit_shut u19_8 trivial
theorem a19_9 : Closes C0 J w19_9 b19_9 h19_9 := unit_shut u19_9 trivial
theorem a19_10 : Closes C0 J w19_10 b19_10 h19_10 := unit_shut u19_10 ⟨a19_9, trivial⟩
theorem a19_11 : Closes C0 J w19_11 b19_11 h19_11 := unit_shut u19_11 ⟨a19_7, a19_8, a19_10, trivial⟩
theorem a19_12 : Closes C0 J w19_12 b19_12 h19_12 := unit_shut u19_12 ⟨a19_0, a19_1, a19_4, a19_11, trivial⟩
theorem c19 : (⟨R19, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a19_12
theorem a20_0 : Closes C0 J w20_0 b20_0 h20_0 := unit_shut u20_0 trivial
theorem a20_1 : Closes C0 J w20_1 b20_1 h20_1 := unit_shut u20_1 trivial
theorem a20_2 : Closes C0 J w20_2 b20_2 h20_2 := unit_shut u20_2 trivial
theorem a20_3 : Closes C0 J w20_3 b20_3 h20_3 := unit_shut u20_3 trivial
theorem a20_4 : Closes C0 J w20_4 b20_4 h20_4 := unit_shut u20_4 trivial
theorem a20_5 : Closes C0 J w20_5 b20_5 h20_5 := unit_shut u20_5 ⟨a20_3, a20_4, trivial⟩
theorem a20_6 : Closes C0 J w20_6 b20_6 h20_6 := unit_shut u20_6 trivial
theorem a20_7 : Closes C0 J w20_7 b20_7 h20_7 := unit_shut u20_7 trivial
theorem a20_8 : Closes C0 J w20_8 b20_8 h20_8 := unit_shut u20_8 trivial
theorem a20_9 : Closes C0 J w20_9 b20_9 h20_9 := unit_shut u20_9 trivial
theorem a20_10 : Closes C0 J w20_10 b20_10 h20_10 := unit_shut u20_10 ⟨a20_6, a20_7, a20_8, a20_9, trivial⟩
theorem a20_11 : Closes C0 J w20_11 b20_11 h20_11 := unit_shut u20_11 ⟨a20_0, a20_1, a20_2, a20_5, a20_10, trivial⟩
theorem c20 : (⟨R20, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a20_11
theorem a21_0 : Closes C0 J w21_0 b21_0 h21_0 := unit_shut u21_0 trivial
theorem a21_1 : Closes C0 J w21_1 b21_1 h21_1 := unit_shut u21_1 ⟨a21_0, trivial⟩
theorem a21_2 : Closes C0 J w21_2 b21_2 h21_2 := unit_shut u21_2 trivial
theorem a21_3 : Closes C0 J w21_3 b21_3 h21_3 := unit_shut u21_3 trivial
theorem a21_4 : Closes C0 J w21_4 b21_4 h21_4 := unit_shut u21_4 trivial
theorem a21_5 : Closes C0 J w21_5 b21_5 h21_5 := unit_shut u21_5 trivial
theorem a21_6 : Closes C0 J w21_6 b21_6 h21_6 := unit_shut u21_6 trivial
theorem a21_7 : Closes C0 J w21_7 b21_7 h21_7 := unit_shut u21_7 ⟨a21_6, trivial⟩
theorem a21_8 : Closes C0 J w21_8 b21_8 h21_8 := unit_shut u21_8 trivial
theorem a21_9 : Closes C0 J w21_9 b21_9 h21_9 := unit_shut u21_9 trivial
theorem a21_10 : Closes C0 J w21_10 b21_10 h21_10 := unit_shut u21_10 ⟨a21_9, trivial⟩
theorem a21_11 : Closes C0 J w21_11 b21_11 h21_11 := unit_shut u21_11 trivial
theorem a21_12 : Closes C0 J w21_12 b21_12 h21_12 := unit_shut u21_12 trivial
theorem a21_13 : Closes C0 J w21_13 b21_13 h21_13 := unit_shut u21_13 trivial
theorem a21_14 : Closes C0 J w21_14 b21_14 h21_14 := unit_shut u21_14 ⟨a21_11, a21_12, a21_13, trivial⟩
theorem a21_15 : Closes C0 J w21_15 b21_15 h21_15 := unit_shut u21_15 trivial
theorem a21_16 : Closes C0 J w21_16 b21_16 h21_16 := unit_shut u21_16 ⟨a21_15, trivial⟩
theorem a21_17 : Closes C0 J w21_17 b21_17 h21_17 := unit_shut u21_17 trivial
theorem a21_18 : Closes C0 J w21_18 b21_18 h21_18 := unit_shut u21_18 ⟨a21_17, trivial⟩
theorem a21_19 : Closes C0 J w21_19 b21_19 h21_19 := unit_shut u21_19 ⟨a21_1, a21_2, a21_3, a21_4, a21_5, a21_7, a21_8, a21_10, a21_14, a21_16, a21_18, trivial⟩
theorem c21 : (⟨R21, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a21_19
theorem a22_0 : Closes C0 J w22_0 b22_0 h22_0 := unit_shut u22_0 trivial
theorem a22_1 : Closes C0 J w22_1 b22_1 h22_1 := unit_shut u22_1 trivial
theorem a22_2 : Closes C0 J w22_2 b22_2 h22_2 := unit_shut u22_2 trivial
theorem a22_3 : Closes C0 J w22_3 b22_3 h22_3 := unit_shut u22_3 trivial
theorem a22_4 : Closes C0 J w22_4 b22_4 h22_4 := unit_shut u22_4 trivial
theorem a22_5 : Closes C0 J w22_5 b22_5 h22_5 := unit_shut u22_5 ⟨a22_4, trivial⟩
theorem a22_6 : Closes C0 J w22_6 b22_6 h22_6 := unit_shut u22_6 trivial
theorem a22_7 : Closes C0 J w22_7 b22_7 h22_7 := unit_shut u22_7 trivial
theorem a22_8 : Closes C0 J w22_8 b22_8 h22_8 := unit_shut u22_8 trivial
theorem a22_9 : Closes C0 J w22_9 b22_9 h22_9 := unit_shut u22_9 trivial
theorem a22_10 : Closes C0 J w22_10 b22_10 h22_10 := unit_shut u22_10 trivial
theorem a22_11 : Closes C0 J w22_11 b22_11 h22_11 := unit_shut u22_11 ⟨a22_0, a22_1, a22_2, a22_3, a22_5, a22_6, a22_7, a22_8, a22_9, a22_10, trivial⟩
theorem a22_12 : Closes C0 J w22_12 b22_12 h22_12 := unit_shut u22_12 ⟨a22_11, trivial⟩
theorem c22 : (⟨R22, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a22_12
theorem a23_0 : Closes C0 J w23_0 b23_0 h23_0 := unit_shut u23_0 trivial
theorem a23_1 : Closes C0 J w23_1 b23_1 h23_1 := unit_shut u23_1 trivial
theorem a23_2 : Closes C0 J w23_2 b23_2 h23_2 := unit_shut u23_2 trivial
theorem a23_3 : Closes C0 J w23_3 b23_3 h23_3 := unit_shut u23_3 trivial
theorem a23_4 : Closes C0 J w23_4 b23_4 h23_4 := unit_shut u23_4 trivial
theorem a23_5 : Closes C0 J w23_5 b23_5 h23_5 := unit_shut u23_5 ⟨a23_3, a23_4, trivial⟩
theorem a23_6 : Closes C0 J w23_6 b23_6 h23_6 := unit_shut u23_6 trivial
theorem a23_7 : Closes C0 J w23_7 b23_7 h23_7 := unit_shut u23_7 trivial
theorem a23_8 : Closes C0 J w23_8 b23_8 h23_8 := unit_shut u23_8 trivial
theorem a23_9 : Closes C0 J w23_9 b23_9 h23_9 := unit_shut u23_9 trivial
theorem a23_10 : Closes C0 J w23_10 b23_10 h23_10 := unit_shut u23_10 ⟨a23_0, a23_1, a23_2, a23_5, a23_6, a23_7, a23_8, a23_9, trivial⟩
theorem a23_11 : Closes C0 J w23_11 b23_11 h23_11 := unit_shut u23_11 ⟨a23_10, trivial⟩
theorem c23 : (⟨R23, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a23_11
theorem a24_0 : Closes C0 J w24_0 b24_0 h24_0 := unit_shut u24_0 trivial
theorem a24_1 : Closes C0 J w24_1 b24_1 h24_1 := unit_shut u24_1 trivial
theorem a24_2 : Closes C0 J w24_2 b24_2 h24_2 := unit_shut u24_2 trivial
theorem a24_3 : Closes C0 J w24_3 b24_3 h24_3 := unit_shut u24_3 trivial
theorem a24_4 : Closes C0 J w24_4 b24_4 h24_4 := unit_shut u24_4 trivial
theorem a24_5 : Closes C0 J w24_5 b24_5 h24_5 := unit_shut u24_5 ⟨a24_4, trivial⟩
theorem a24_6 : Closes C0 J w24_6 b24_6 h24_6 := unit_shut u24_6 ⟨a24_0, a24_1, a24_2, a24_3, a24_5, trivial⟩
theorem a24_7 : Closes C0 J w24_7 b24_7 h24_7 := unit_shut u24_7 trivial
theorem a24_8 : Closes C0 J w24_8 b24_8 h24_8 := unit_shut u24_8 trivial
theorem a24_9 : Closes C0 J w24_9 b24_9 h24_9 := unit_shut u24_9 trivial
theorem a24_10 : Closes C0 J w24_10 b24_10 h24_10 := unit_shut u24_10 ⟨a24_6, a24_7, a24_8, a24_9, trivial⟩
theorem c24 : (⟨R24, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a24_10
theorem a25_0 : Closes C0 J w25_0 b25_0 h25_0 := unit_shut u25_0 trivial
theorem a25_1 : Closes C0 J w25_1 b25_1 h25_1 := unit_shut u25_1 trivial
theorem a25_2 : Closes C0 J w25_2 b25_2 h25_2 := unit_shut u25_2 trivial
theorem a25_3 : Closes C0 J w25_3 b25_3 h25_3 := unit_shut u25_3 trivial
theorem a25_4 : Closes C0 J w25_4 b25_4 h25_4 := unit_shut u25_4 ⟨a25_0, a25_1, a25_2, a25_3, trivial⟩
theorem a25_5 : Closes C0 J w25_5 b25_5 h25_5 := unit_shut u25_5 trivial
theorem a25_6 : Closes C0 J w25_6 b25_6 h25_6 := unit_shut u25_6 ⟨a25_5, trivial⟩
theorem a25_7 : Closes C0 J w25_7 b25_7 h25_7 := unit_shut u25_7 ⟨a25_4, a25_6, trivial⟩
theorem c25 : (⟨R25, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a25_7
theorem a26_0 : Closes C0 J w26_0 b26_0 h26_0 := unit_shut u26_0 trivial
theorem a26_1 : Closes C0 J w26_1 b26_1 h26_1 := unit_shut u26_1 trivial
theorem a26_2 : Closes C0 J w26_2 b26_2 h26_2 := unit_shut u26_2 trivial
theorem a26_3 : Closes C0 J w26_3 b26_3 h26_3 := unit_shut u26_3 trivial
theorem a26_4 : Closes C0 J w26_4 b26_4 h26_4 := unit_shut u26_4 ⟨a26_0, a26_1, a26_2, a26_3, trivial⟩
theorem a26_5 : Closes C0 J w26_5 b26_5 h26_5 := unit_shut u26_5 trivial
theorem a26_6 : Closes C0 J w26_6 b26_6 h26_6 := unit_shut u26_6 ⟨a26_5, trivial⟩
theorem a26_7 : Closes C0 J w26_7 b26_7 h26_7 := unit_shut u26_7 ⟨a26_4, a26_6, trivial⟩
theorem c26 : (⟨R26, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a26_7
theorem a27_0 : Closes C0 J w27_0 b27_0 h27_0 := unit_shut u27_0 trivial
theorem a27_1 : Closes C0 J w27_1 b27_1 h27_1 := unit_shut u27_1 ⟨a27_0, trivial⟩
theorem a27_2 : Closes C0 J w27_2 b27_2 h27_2 := unit_shut u27_2 ⟨a27_1, trivial⟩
theorem c27 : (⟨R27, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a27_2
theorem a28_0 : Closes C0 J w28_0 b28_0 h28_0 := unit_shut u28_0 trivial
theorem a28_1 : Closes C0 J w28_1 b28_1 h28_1 := unit_shut u28_1 trivial
theorem a28_2 : Closes C0 J w28_2 b28_2 h28_2 := unit_shut u28_2 trivial
theorem a28_3 : Closes C0 J w28_3 b28_3 h28_3 := unit_shut u28_3 trivial
theorem a28_4 : Closes C0 J w28_4 b28_4 h28_4 := unit_shut u28_4 trivial
theorem a28_5 : Closes C0 J w28_5 b28_5 h28_5 := unit_shut u28_5 trivial
theorem a28_6 : Closes C0 J w28_6 b28_6 h28_6 := unit_shut u28_6 trivial
theorem a28_7 : Closes C0 J w28_7 b28_7 h28_7 := unit_shut u28_7 ⟨a28_4, a28_5, a28_6, trivial⟩
theorem a28_8 : Closes C0 J w28_8 b28_8 h28_8 := unit_shut u28_8 trivial
theorem a28_9 : Closes C0 J w28_9 b28_9 h28_9 := unit_shut u28_9 trivial
theorem a28_10 : Closes C0 J w28_10 b28_10 h28_10 := unit_shut u28_10 trivial
theorem a28_11 : Closes C0 J w28_11 b28_11 h28_11 := unit_shut u28_11 ⟨a28_8, a28_9, a28_10, trivial⟩
theorem a28_12 : Closes C0 J w28_12 b28_12 h28_12 := unit_shut u28_12 trivial
theorem a28_13 : Closes C0 J w28_13 b28_13 h28_13 := unit_shut u28_13 ⟨a28_0, a28_1, a28_2, a28_3, a28_7, a28_11, a28_12, trivial⟩
theorem a28_14 : Closes C0 J w28_14 b28_14 h28_14 := unit_shut u28_14 trivial
theorem a28_15 : Closes C0 J w28_15 b28_15 h28_15 := unit_shut u28_15 trivial
theorem a28_16 : Closes C0 J w28_16 b28_16 h28_16 := unit_shut u28_16 trivial
theorem a28_17 : Closes C0 J w28_17 b28_17 h28_17 := unit_shut u28_17 trivial
theorem a28_18 : Closes C0 J w28_18 b28_18 h28_18 := unit_shut u28_18 ⟨a28_14, a28_15, a28_16, a28_17, trivial⟩
theorem a28_19 : Closes C0 J w28_19 b28_19 h28_19 := unit_shut u28_19 trivial
theorem a28_20 : Closes C0 J w28_20 b28_20 h28_20 := unit_shut u28_20 ⟨a28_13, a28_18, a28_19, trivial⟩
theorem c28 : (⟨R28, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a28_20
theorem a29_0 : Closes C0 J w29_0 b29_0 h29_0 := unit_shut u29_0 trivial
theorem a29_1 : Closes C0 J w29_1 b29_1 h29_1 := unit_shut u29_1 ⟨a29_0, trivial⟩
theorem a29_2 : Closes C0 J w29_2 b29_2 h29_2 := unit_shut u29_2 trivial
theorem a29_3 : Closes C0 J w29_3 b29_3 h29_3 := unit_shut u29_3 trivial
theorem a29_4 : Closes C0 J w29_4 b29_4 h29_4 := unit_shut u29_4 ⟨a29_3, trivial⟩
theorem a29_5 : Closes C0 J w29_5 b29_5 h29_5 := unit_shut u29_5 trivial
theorem a29_6 : Closes C0 J w29_6 b29_6 h29_6 := unit_shut u29_6 ⟨a29_5, trivial⟩
theorem a29_7 : Closes C0 J w29_7 b29_7 h29_7 := unit_shut u29_7 ⟨a29_1, a29_2, a29_4, a29_6, trivial⟩
theorem a29_8 : Closes C0 J w29_8 b29_8 h29_8 := unit_shut u29_8 trivial
theorem a29_9 : Closes C0 J w29_9 b29_9 h29_9 := unit_shut u29_9 ⟨a29_8, trivial⟩
theorem a29_10 : Closes C0 J w29_10 b29_10 h29_10 := unit_shut u29_10 ⟨a29_9, trivial⟩
theorem a29_11 : Closes C0 J w29_11 b29_11 h29_11 := unit_shut u29_11 ⟨a29_7, a29_10, trivial⟩
theorem c29 : (⟨R29, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a29_11
theorem a30_0 : Closes C0 J w30_0 b30_0 h30_0 := unit_shut u30_0 trivial
theorem a30_1 : Closes C0 J w30_1 b30_1 h30_1 := unit_shut u30_1 ⟨a30_0, trivial⟩
theorem a30_2 : Closes C0 J w30_2 b30_2 h30_2 := unit_shut u30_2 trivial
theorem a30_3 : Closes C0 J w30_3 b30_3 h30_3 := unit_shut u30_3 trivial
theorem a30_4 : Closes C0 J w30_4 b30_4 h30_4 := unit_shut u30_4 ⟨a30_3, trivial⟩
theorem a30_5 : Closes C0 J w30_5 b30_5 h30_5 := unit_shut u30_5 trivial
theorem a30_6 : Closes C0 J w30_6 b30_6 h30_6 := unit_shut u30_6 ⟨a30_5, trivial⟩
theorem a30_7 : Closes C0 J w30_7 b30_7 h30_7 := unit_shut u30_7 trivial
theorem a30_8 : Closes C0 J w30_8 b30_8 h30_8 := unit_shut u30_8 ⟨a30_7, trivial⟩
theorem a30_9 : Closes C0 J w30_9 b30_9 h30_9 := unit_shut u30_9 ⟨a30_8, trivial⟩
theorem a30_10 : Closes C0 J w30_10 b30_10 h30_10 := unit_shut u30_10 ⟨a30_1, a30_2, a30_4, a30_6, a30_9, trivial⟩
theorem c30 : (⟨R30, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a30_10
theorem a31_0 : Closes C0 J w31_0 b31_0 h31_0 := unit_shut u31_0 trivial
theorem a31_1 : Closes C0 J w31_1 b31_1 h31_1 := unit_shut u31_1 trivial
theorem a31_2 : Closes C0 J w31_2 b31_2 h31_2 := unit_shut u31_2 trivial
theorem a31_3 : Closes C0 J w31_3 b31_3 h31_3 := unit_shut u31_3 trivial
theorem a31_4 : Closes C0 J w31_4 b31_4 h31_4 := unit_shut u31_4 trivial
theorem a31_5 : Closes C0 J w31_5 b31_5 h31_5 := unit_shut u31_5 trivial
theorem a31_6 : Closes C0 J w31_6 b31_6 h31_6 := unit_shut u31_6 trivial
theorem a31_7 : Closes C0 J w31_7 b31_7 h31_7 := unit_shut u31_7 trivial
theorem a31_8 : Closes C0 J w31_8 b31_8 h31_8 := unit_shut u31_8 trivial
theorem a31_9 : Closes C0 J w31_9 b31_9 h31_9 := unit_shut u31_9 trivial
theorem a31_10 : Closes C0 J w31_10 b31_10 h31_10 := unit_shut u31_10 trivial
theorem a31_11 : Closes C0 J w31_11 b31_11 h31_11 := unit_shut u31_11 ⟨a31_0, a31_1, a31_2, a31_3, a31_4, a31_5, a31_6, a31_7, a31_8, a31_9, a31_10, trivial⟩
theorem c31 : (⟨R31, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a31_11
theorem a32_0 : Closes C0 J w32_0 b32_0 h32_0 := unit_shut u32_0 trivial
theorem a32_1 : Closes C0 J w32_1 b32_1 h32_1 := unit_shut u32_1 trivial
theorem a32_2 : Closes C0 J w32_2 b32_2 h32_2 := unit_shut u32_2 trivial
theorem a32_3 : Closes C0 J w32_3 b32_3 h32_3 := unit_shut u32_3 trivial
theorem a32_4 : Closes C0 J w32_4 b32_4 h32_4 := unit_shut u32_4 ⟨a32_0, a32_1, a32_2, a32_3, trivial⟩
theorem a32_5 : Closes C0 J w32_5 b32_5 h32_5 := unit_shut u32_5 trivial
theorem a32_6 : Closes C0 J w32_6 b32_6 h32_6 := unit_shut u32_6 ⟨a32_4, a32_5, trivial⟩
theorem c32 : (⟨R32, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a32_6
theorem a33_0 : Closes C0 J w33_0 b33_0 h33_0 := unit_shut u33_0 trivial
theorem a33_1 : Closes C0 J w33_1 b33_1 h33_1 := unit_shut u33_1 trivial
theorem a33_2 : Closes C0 J w33_2 b33_2 h33_2 := unit_shut u33_2 trivial
theorem a33_3 : Closes C0 J w33_3 b33_3 h33_3 := unit_shut u33_3 ⟨a33_0, a33_1, a33_2, trivial⟩
theorem a33_4 : Closes C0 J w33_4 b33_4 h33_4 := unit_shut u33_4 trivial
theorem a33_5 : Closes C0 J w33_5 b33_5 h33_5 := unit_shut u33_5 ⟨a33_4, trivial⟩
theorem a33_6 : Closes C0 J w33_6 b33_6 h33_6 := unit_shut u33_6 trivial
theorem a33_7 : Closes C0 J w33_7 b33_7 h33_7 := unit_shut u33_7 ⟨a33_6, trivial⟩
theorem a33_8 : Closes C0 J w33_8 b33_8 h33_8 := unit_shut u33_8 trivial
theorem a33_9 : Closes C0 J w33_9 b33_9 h33_9 := unit_shut u33_9 ⟨a33_7, a33_8, trivial⟩
theorem a33_10 : Closes C0 J w33_10 b33_10 h33_10 := unit_shut u33_10 ⟨a33_3, a33_5, a33_9, trivial⟩
theorem a33_11 : Closes C0 J w33_11 b33_11 h33_11 := unit_shut u33_11 ⟨a33_10, trivial⟩
theorem c33 : (⟨R33, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a33_11
theorem a34_0 : Closes C0 J w34_0 b34_0 h34_0 := unit_shut u34_0 trivial
theorem a34_1 : Closes C0 J w34_1 b34_1 h34_1 := unit_shut u34_1 trivial
theorem a34_2 : Closes C0 J w34_2 b34_2 h34_2 := unit_shut u34_2 trivial
theorem a34_3 : Closes C0 J w34_3 b34_3 h34_3 := unit_shut u34_3 trivial
theorem a34_4 : Closes C0 J w34_4 b34_4 h34_4 := unit_shut u34_4 trivial
theorem a34_5 : Closes C0 J w34_5 b34_5 h34_5 := unit_shut u34_5 ⟨a34_0, a34_1, a34_2, a34_3, a34_4, trivial⟩
theorem c34 : (⟨R34, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a34_5
theorem a35_0 : Closes C0 J w35_0 b35_0 h35_0 := unit_shut u35_0 trivial
theorem a35_1 : Closes C0 J w35_1 b35_1 h35_1 := unit_shut u35_1 trivial
theorem a35_2 : Closes C0 J w35_2 b35_2 h35_2 := unit_shut u35_2 trivial
theorem a35_3 : Closes C0 J w35_3 b35_3 h35_3 := unit_shut u35_3 trivial
theorem a35_4 : Closes C0 J w35_4 b35_4 h35_4 := unit_shut u35_4 trivial
theorem a35_5 : Closes C0 J w35_5 b35_5 h35_5 := unit_shut u35_5 ⟨a35_0, a35_1, a35_2, a35_3, a35_4, trivial⟩
theorem a35_6 : Closes C0 J w35_6 b35_6 h35_6 := unit_shut u35_6 ⟨a35_5, trivial⟩
theorem c35 : (⟨R35, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a35_6
theorem a36_0 : Closes C0 J w36_0 b36_0 h36_0 := unit_shut u36_0 trivial
theorem a36_1 : Closes C0 J w36_1 b36_1 h36_1 := unit_shut u36_1 trivial
theorem a36_2 : Closes C0 J w36_2 b36_2 h36_2 := unit_shut u36_2 ⟨a36_0, a36_1, trivial⟩
theorem a36_3 : Closes C0 J w36_3 b36_3 h36_3 := unit_shut u36_3 trivial
theorem a36_4 : Closes C0 J w36_4 b36_4 h36_4 := unit_shut u36_4 trivial
theorem a36_5 : Closes C0 J w36_5 b36_5 h36_5 := unit_shut u36_5 ⟨a36_4, trivial⟩
theorem a36_6 : Closes C0 J w36_6 b36_6 h36_6 := unit_shut u36_6 ⟨a36_2, a36_3, a36_5, trivial⟩
theorem c36 : (⟨R36, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a36_6
theorem a37_0 : Closes C0 J w37_0 b37_0 h37_0 := unit_shut u37_0 trivial
theorem a37_1 : Closes C0 J w37_1 b37_1 h37_1 := unit_shut u37_1 ⟨a37_0, trivial⟩
theorem a37_2 : Closes C0 J w37_2 b37_2 h37_2 := unit_shut u37_2 ⟨a37_1, trivial⟩
theorem c37 : (⟨R37, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a37_2
theorem a38_0 : Closes C0 J w38_0 b38_0 h38_0 := unit_shut u38_0 trivial
theorem a38_1 : Closes C0 J w38_1 b38_1 h38_1 := unit_shut u38_1 ⟨a38_0, trivial⟩
theorem a38_2 : Closes C0 J w38_2 b38_2 h38_2 := unit_shut u38_2 ⟨a38_1, trivial⟩
theorem c38 : (⟨R38, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a38_2
theorem a39_0 : Closes C0 J w39_0 b39_0 h39_0 := unit_shut u39_0 trivial
theorem a39_1 : Closes C0 J w39_1 b39_1 h39_1 := unit_shut u39_1 trivial
theorem a39_2 : Closes C0 J w39_2 b39_2 h39_2 := unit_shut u39_2 trivial
theorem a39_3 : Closes C0 J w39_3 b39_3 h39_3 := unit_shut u39_3 ⟨a39_2, trivial⟩
theorem a39_4 : Closes C0 J w39_4 b39_4 h39_4 := unit_shut u39_4 trivial
theorem a39_5 : Closes C0 J w39_5 b39_5 h39_5 := unit_shut u39_5 ⟨a39_4, trivial⟩
theorem a39_6 : Closes C0 J w39_6 b39_6 h39_6 := unit_shut u39_6 trivial
theorem a39_7 : Closes C0 J w39_7 b39_7 h39_7 := unit_shut u39_7 ⟨a39_6, trivial⟩
theorem a39_8 : Closes C0 J w39_8 b39_8 h39_8 := unit_shut u39_8 ⟨a39_7, trivial⟩
theorem a39_9 : Closes C0 J w39_9 b39_9 h39_9 := unit_shut u39_9 ⟨a39_0, a39_1, a39_3, a39_5, a39_8, trivial⟩
theorem c39 : (⟨R39, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a39_9
theorem a40_0 : Closes C0 J w40_0 b40_0 h40_0 := unit_shut u40_0 trivial
theorem a40_1 : Closes C0 J w40_1 b40_1 h40_1 := unit_shut u40_1 ⟨a40_0, trivial⟩
theorem a40_2 : Closes C0 J w40_2 b40_2 h40_2 := unit_shut u40_2 trivial
theorem a40_3 : Closes C0 J w40_3 b40_3 h40_3 := unit_shut u40_3 ⟨a40_1, a40_2, trivial⟩
theorem a40_4 : Closes C0 J w40_4 b40_4 h40_4 := unit_shut u40_4 ⟨a40_3, trivial⟩
theorem c40 : (⟨R40, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a40_4
theorem a41_0 : Closes C0 J w41_0 b41_0 h41_0 := unit_shut u41_0 trivial
theorem a41_1 : Closes C0 J w41_1 b41_1 h41_1 := unit_shut u41_1 trivial
theorem a41_2 : Closes C0 J w41_2 b41_2 h41_2 := unit_shut u41_2 trivial
theorem a41_3 : Closes C0 J w41_3 b41_3 h41_3 := unit_shut u41_3 trivial
theorem a41_4 : Closes C0 J w41_4 b41_4 h41_4 := unit_shut u41_4 trivial
theorem a41_5 : Closes C0 J w41_5 b41_5 h41_5 := unit_shut u41_5 ⟨a41_0, a41_1, a41_2, a41_3, a41_4, trivial⟩
theorem c41 : (⟨R41, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a41_5
theorem a42_0 : Closes C0 J w42_0 b42_0 h42_0 := unit_shut u42_0 trivial
theorem a42_1 : Closes C0 J w42_1 b42_1 h42_1 := unit_shut u42_1 ⟨a42_0, trivial⟩
theorem c42 : (⟨R42, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a42_1
theorem a43_0 : Closes C0 J w43_0 b43_0 h43_0 := unit_shut u43_0 trivial
theorem a43_1 : Closes C0 J w43_1 b43_1 h43_1 := unit_shut u43_1 trivial
theorem a43_2 : Closes C0 J w43_2 b43_2 h43_2 := unit_shut u43_2 trivial
theorem a43_3 : Closes C0 J w43_3 b43_3 h43_3 := unit_shut u43_3 trivial
theorem a43_4 : Closes C0 J w43_4 b43_4 h43_4 := unit_shut u43_4 trivial
theorem a43_5 : Closes C0 J w43_5 b43_5 h43_5 := unit_shut u43_5 ⟨a43_0, a43_1, a43_2, a43_3, a43_4, trivial⟩
theorem c43 : (⟨R43, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a43_5
theorem a44_0 : Closes C0 J w44_0 b44_0 h44_0 := unit_shut u44_0 trivial
theorem a44_1 : Closes C0 J w44_1 b44_1 h44_1 := unit_shut u44_1 ⟨a44_0, trivial⟩
theorem c44 : (⟨R44, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a44_1
theorem a45_0 : Closes C0 J w45_0 b45_0 h45_0 := unit_shut u45_0 trivial
theorem a45_1 : Closes C0 J w45_1 b45_1 h45_1 := unit_shut u45_1 ⟨a45_0, trivial⟩
theorem a45_2 : Closes C0 J w45_2 b45_2 h45_2 := unit_shut u45_2 ⟨a45_1, trivial⟩
theorem c45 : (⟨R45, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a45_2
theorem a46_0 : Closes C0 J w46_0 b46_0 h46_0 := unit_shut u46_0 trivial
theorem a46_1 : Closes C0 J w46_1 b46_1 h46_1 := unit_shut u46_1 ⟨a46_0, trivial⟩
theorem a46_2 : Closes C0 J w46_2 b46_2 h46_2 := unit_shut u46_2 ⟨a46_1, trivial⟩
theorem a46_3 : Closes C0 J w46_3 b46_3 h46_3 := unit_shut u46_3 trivial
theorem a46_4 : Closes C0 J w46_4 b46_4 h46_4 := unit_shut u46_4 ⟨a46_2, a46_3, trivial⟩
theorem a46_5 : Closes C0 J w46_5 b46_5 h46_5 := unit_shut u46_5 ⟨a46_4, trivial⟩
theorem c46 : (⟨R46, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a46_5
theorem a47_0 : Closes C0 J w47_0 b47_0 h47_0 := unit_shut u47_0 trivial
theorem a47_1 : Closes C0 J w47_1 b47_1 h47_1 := unit_shut u47_1 ⟨a47_0, trivial⟩
theorem c47 : (⟨R47, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a47_1
theorem a48_0 : Closes C0 J w48_0 b48_0 h48_0 := unit_shut u48_0 trivial
theorem a48_1 : Closes C0 J w48_1 b48_1 h48_1 := unit_shut u48_1 ⟨a48_0, trivial⟩
theorem a48_2 : Closes C0 J w48_2 b48_2 h48_2 := unit_shut u48_2 ⟨a48_1, trivial⟩
theorem c48 : (⟨R48, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a48_2
theorem a49_0 : Closes C0 J w49_0 b49_0 h49_0 := unit_shut u49_0 trivial
theorem c49 : (⟨R49, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a49_0
theorem a50_0 : Closes C0 J w50_0 b50_0 h50_0 := unit_shut u50_0 trivial
theorem a50_1 : Closes C0 J w50_1 b50_1 h50_1 := unit_shut u50_1 ⟨a50_0, trivial⟩
theorem a50_2 : Closes C0 J w50_2 b50_2 h50_2 := unit_shut u50_2 ⟨a50_1, trivial⟩
theorem c50 : (⟨R50, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a50_2
theorem a51_0 : Closes C0 J w51_0 b51_0 h51_0 := unit_shut u51_0 trivial
theorem c51 : (⟨R51, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a51_0
theorem a52_0 : Closes C0 J w52_0 b52_0 h52_0 := unit_shut u52_0 trivial
theorem c52 : (⟨R52, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a52_0
theorem a53_0 : Closes C0 J w53_0 b53_0 h53_0 := unit_shut u53_0 trivial
theorem c53 : (⟨R53, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a53_0
def Q0 : List (List ℕ) := [R0, R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12, R13, R14, R15, R16, R17, R18, R19, R20, R21, R22, R23, R24, R25, R26, R27, R28, R29, R30, R31, R32, R33, R34, R35, R36, R37, R38, R39, R40, R41, R42, R43, R44, R45, R46, R47, R48, R49]
theorem q0 : Shuts J N C0 Q0 := .cons c0 (.cons c1 (.cons c2 (.cons c3 (.cons c4 (.cons c5 (.cons c6 (.cons c7 (.cons c8 (.cons c9 (.cons c10 (.cons c11 (.cons c12 (.cons c13 (.cons c14 (.cons c15 (.cons c16 (.cons c17 (.cons c18 (.cons c19 (.cons c20 (.cons c21 (.cons c22 (.cons c23 (.cons c24 (.cons c25 (.cons c26 (.cons c27 (.cons c28 (.cons c29 (.cons c30 (.cons c31 (.cons c32 (.cons c33 (.cons c34 (.cons c35 (.cons c36 (.cons c37 (.cons c38 (.cons c39 (.cons c40 (.cons c41 (.cons c42 (.cons c43 (.cons c44 (.cons c45 (.cons c46 (.cons c47 (.cons c48 (.cons c49 (.nil))))))))))))))))))))))))))))))))))))))))))))))))))
def Q1 : List (List ℕ) := [R50, R51, R52, R53]
theorem q1 : Shuts J N C0 Q1 := .cons c50 (.cons c51 (.cons c52 (.cons c53 (.nil))))
theorem search : Search J C00 N :=
  roots_ok (rh := 7) (R := Q0 ++ (Q1)) tabOk_C00 (q0.append q1)
    (by decide +kernel) (by norm_num) (by norm_num) (by decide)
/-- **The hull of a minimizer of this class is one of the hulls of the list.** -/
theorem among (h07 : Known) : Among HH nH 1 1 := search_zero h07 search good rfl rfl (none9 h07)

end T28.Gen.C11
#print axioms T28.Gen.C11.among
