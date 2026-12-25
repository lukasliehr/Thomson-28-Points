import T28.HullCertData9
import T28.FaceConst
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
/-! # The table with nine labels: checks at the nodes -/
namespace T28.Nine
open HC1 HC9 Face.K
open Face
theorem nodeS24 : mkS T B 40 960 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL24 : mkL T B 40 960 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS25 : mkS T B 40 1000 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL25 : mkL T B 40 1000 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS26 : mkS T B 40 1040 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL26 : mkL T B 40 1040 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS27 : mkS T B 40 1080 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL27 : mkL T B 40 1080 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS28 : mkS T B 40 1120 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL28 : mkL T B 40 1120 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS29 : mkS T B 40 1160 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL29 : mkL T B 40 1160 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS30 : mkS T B 40 1200 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL30 : mkL T B 40 1200 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS31 : mkS T B 40 1240 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL31 : mkL T B 40 1240 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS32 : mkS T B 40 1280 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL32 : mkL T B 40 1280 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS33 : mkS T B 40 1320 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL33 : mkL T B 40 1320 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS34 : mkS T B 40 1360 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL34 : mkL T B 40 1360 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS35 : mkS T B 40 1400 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL35 : mkL T B 40 1400 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
end T28.Nine
