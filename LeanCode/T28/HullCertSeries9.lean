import T28.HullCertData9
import T28.HullCertGeo
import T28.FaceOuter
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
/-! # The table with nine labels: checks of the energy series, the sides and the constants -/
namespace T28.Nine
open T28.Cls T28.Face T28.Face.K
theorem ve : vecs T.X b [0, 1, 2, 3] = true := by decide +kernel
theorem sS : chkS p (K.sum H) H rowS (vS b) = true := by decide +kernel
theorem sL : chkL p (K.sum H) H rowL (vL b) = true := by decide +kernel
theorem ou : outOK 2269007733883335972287082669296112915239349672942191252221331572442536403137824056312817862695551072066953619064625508194663368599769448406663254670871573830845597595897613333042429214224697474472410882236254024057110212260250671521235807709272244389361641091086035023229622419456 1134503866941667986143541334648056457619674836471095626110665786221268201568912028156408931347775536033476809532312754097331684299884724203331627335435786915422798797948806666521214607112348737236205441118127012028555106130125335760617903854636122194680820545543017511614811209728 p H [1202, 1484, 1766, 1907, 1977, 2048] [994, 1030, 1067] [945, 969, 1017] [947, 960, 966, 973, 1026] = true := by decide +kernel
/-- the data of the certificate -/
def C9 : HC1.Dat := ⟨p, m, H, b, T⟩
theorem ok : C9.OK where
  len := by decide +kernel
  side := ⟨by decide +kernel, sS, sL⟩
  out := outer_of ou
  lam := by decide +kernel
  vb := (vecs_sound ve).1
  vx := fun c hc o ho => (vecs_sound ve).2.1 c (by simp; omega) o (by simp; omega)
  edge := fun c hc o ho => (vecs_sound ve).2.2 c (by simp; omega) o (by simp; omega)
end T28.Nine
