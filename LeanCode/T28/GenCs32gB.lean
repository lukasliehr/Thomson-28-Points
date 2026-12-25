import T28.GenCs32gT

/-! # Class s32g: checks of the tables (written by work/genw/mkw.py) -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace T28.Gen.Cs32g
theorem tab : GenW.tabChk4 W = true := by decide +kernel
theorem der : GenW.derOK W 2 C0 C1 C2 = true := by decide +kernel
theorem scale : GenW.scaleOK 1 C0 CK = true := by decide +kernel
end T28.Gen.Cs32g
end
