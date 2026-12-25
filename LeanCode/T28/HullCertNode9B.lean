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
theorem nodeS12 : mkS T B 40 480 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL12 : mkL T B 40 480 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS13 : mkS T B 40 520 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL13 : mkL T B 40 520 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS14 : mkS T B 40 560 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL14 : mkL T B 40 560 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS15 : mkS T B 40 600 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL15 : mkL T B 40 600 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS16 : mkS T B 40 640 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL16 : mkL T B 40 640 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS17 : mkS T B 40 680 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL17 : mkL T B 40 680 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS18 : mkS T B 40 720 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL18 : mkL T B 40 720 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS19 : mkS T B 40 760 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL19 : mkL T B 40 760 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS20 : mkS T B 40 800 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL20 : mkL T B 40 800 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS21 : mkS T B 40 840 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL21 : mkL T B 40 840 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS22 : mkS T B 40 880 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL22 : mkL T B 40 880 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS23 : mkS T B 40 920 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL23 : mkL T B 40 920 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
end T28.Nine
