import T28.EightI71D
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T28.C8.I71
open T28.Cls T28.Face T28.Face.K

theorem s80 : words (leaf T L8 B8 0 0 8) 17303559 7 0 2 1 = true := by decide +kernel
theorem s81 : words (leaf T L8 B8 0 0 8) 17303559 7 1 2 256 = true := by decide +kernel
end T28.C8.I71
