import T28.GenCs23gT

/-! # Class s23g: checks of the tables (written by work/genw/mkw.py) -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace T28.Gen.Cs23g
theorem tab : GenW.tabChk4 W = true := by decide +kernel
theorem der : GenW.derOK W 3 C0 C1 C2 = true := by decide +kernel
theorem scale : GenW.scaleOK 2 C0 CK = true := by decide +kernel
end T28.Gen.Cs23g
end
