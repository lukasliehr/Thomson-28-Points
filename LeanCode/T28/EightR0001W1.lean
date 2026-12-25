import T28.EightR0001D
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T28.C8.R0001
open T28.Cls T28.Face T28.Face.K

theorem s70 : words (leaf T L7 B7 0 0 7) 117901063 6 0 2 1 = true := by decide +kernel
theorem s71 : words (leaf T L7 B7 0 0 7) 117901063 6 1 2 256 = true := by decide +kernel
end T28.C8.R0001
