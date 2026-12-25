import T28.HullCertData9
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
/-! # The table with nine labels: the entries come from the library -/
namespace T28.Nine
open HC1 HC9 Face.K
theorem cells0 : cells DT h0 B nB P O 500 0 = true := by decide +kernel
theorem cells1 : cells DT h0 B nB P O 500 500 = true := by decide +kernel
theorem cells2 : cells DT h0 B nB P O 500 1000 = true := by decide +kernel
theorem cells3 : cells DT h0 B nB P O 500 1500 = true := by decide +kernel
theorem cells4 : cells DT h0 B nB P O 500 2000 = true := by decide +kernel
theorem cells5 : cells DT h0 B nB P O 500 2500 = true := by decide +kernel
theorem cells6 : cells DT h0 B nB P O 500 3000 = true := by decide +kernel
theorem cells7 : cells DT h0 B nB P O 500 3500 = true := by decide +kernel
theorem cells8 : cells DT h0 B nB P O 500 4000 = true := by decide +kernel
theorem cells9 : cells DT h0 B nB P O 500 4500 = true := by decide +kernel
theorem cells10 : cells DT h0 B nB P O 500 5000 = true := by decide +kernel
theorem cells11 : cells DT h0 B nB P O 500 5500 = true := by decide +kernel
theorem cells12 : cells DT h0 B nB P O 500 6000 = true := by decide +kernel
theorem cells13 : cells DT h0 B nB P O 500 6500 = true := by decide +kernel
theorem cells14 : cells DT h0 B nB P O 500 7000 = true := by decide +kernel
theorem cells15 : cells DT h0 B nB P O 500 7500 = true := by decide +kernel
theorem cells16 : cells DT h0 B nB P O 500 8000 = true := by decide +kernel
theorem cells17 : cells DT h0 B nB P O 500 8500 = true := by decide +kernel
theorem cells18 : cells DT h0 B nB P O 500 9000 = true := by decide +kernel
theorem cells19 : cells DT h0 B nB P O 500 9500 = true := by decide +kernel
theorem cells20 : cells DT h0 B nB P O 500 10000 = true := by decide +kernel
theorem cells21 : cells DT h0 B nB P O 500 10500 = true := by decide +kernel
theorem cells22 : cells DT h0 B nB P O 500 11000 = true := by decide +kernel
theorem cells23 : cells DT h0 B nB P O 500 11500 = true := by decide +kernel
theorem cells24 : cells DT h0 B nB P O 500 12000 = true := by decide +kernel
theorem cells25 : cells DT h0 B nB P O 500 12500 = true := by decide +kernel
theorem cells26 : cells DT h0 B nB P O 500 13000 = true := by decide +kernel
theorem cells27 : cells DT h0 B nB P O 500 13500 = true := by decide +kernel
theorem cells28 : cells DT h0 B nB P O 500 14000 = true := by decide +kernel
theorem cells29 : cells DT h0 B nB P O 490 14500 = true := by decide +kernel
end T28.Nine
