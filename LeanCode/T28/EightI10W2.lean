import T28.EightI10D
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T28.C8.I10
open T28.Cls T28.Face T28.Face.K

theorem s82 : words (leaf T L8 B8 0 0 8) 526337 7 2 2 65536 = true := by decide +kernel
end T28.C8.I10
