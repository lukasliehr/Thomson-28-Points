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
theorem nodeS60 : mkS T B 40 2400 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL60 : mkL T B 40 2400 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS61 : mkS T B 40 2440 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL61 : mkL T B 40 2440 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS62 : mkS T B 40 2480 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL62 : mkL T B 40 2480 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS63 : mkS T B 40 2520 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL63 : mkL T B 40 2520 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS64 : mkS T B 40 2560 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL64 : mkL T B 40 2560 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS65 : mkS T B 40 2600 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL65 : mkL T B 40 2600 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS66 : mkS T B 40 2640 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL66 : mkL T B 40 2640 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS67 : mkS T B 40 2680 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL67 : mkL T B 40 2680 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS68 : mkS T B 10 2720 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL68 : mkL T B 10 2720 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
end T28.Nine
