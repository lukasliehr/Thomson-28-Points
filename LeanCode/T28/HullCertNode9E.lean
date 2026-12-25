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
theorem nodeS48 : mkS T B 40 1920 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL48 : mkL T B 40 1920 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS49 : mkS T B 40 1960 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL49 : mkL T B 40 1960 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS50 : mkS T B 40 2000 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL50 : mkL T B 40 2000 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS51 : mkS T B 40 2040 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL51 : mkL T B 40 2040 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS52 : mkS T B 40 2080 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL52 : mkL T B 40 2080 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS53 : mkS T B 40 2120 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL53 : mkL T B 40 2120 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS54 : mkS T B 40 2160 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL54 : mkL T B 40 2160 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS55 : mkS T B 40 2200 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL55 : mkL T B 40 2200 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS56 : mkS T B 40 2240 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL56 : mkL T B 40 2240 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS57 : mkS T B 40 2280 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL57 : mkL T B 40 2280 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS58 : mkS T B 40 2320 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL58 : mkL T B 40 2320 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem nodeS59 : mkS T B 40 2360 (fun l => allS p m rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem nodeL59 : mkL T B 40 2360 (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
end T28.Nine
