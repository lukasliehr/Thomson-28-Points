import T28.GenListA
import T28.OneRow171

/-! # Hull 171 of the list `A` is the row `R171.adj`, with the labels 1 to 28 of the list -/
set_option maxRecDepth 100000
theorem T28.Gen.five171 : T28.Gen.rowChk (T28.Gen.hullAt T28.Gen.A.HL 171) T28.One.R171.adj [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] = true := by decide +kernel
