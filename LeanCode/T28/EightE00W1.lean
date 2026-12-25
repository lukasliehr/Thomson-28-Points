import T28.EightE00D
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T28.C8.E00
open T28.Cls T28.Face T28.Face.K

theorem s81 : words (leaf T L8 B8 0 0 8) 526336 7 1 2 256 = true := by decide +kernel
theorem s82 : words (leaf T L8 B8 0 0 8) 526336 7 2 2 65536 = true := by decide +kernel
end T28.C8.E00
