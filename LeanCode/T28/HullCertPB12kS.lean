import T28.HullCertPB12kD
import T28.FaceOuter
import T28.GenClose
import T28.HullCertPUse
import T28.SplitOrd
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T28.HC1.PB12k
open T28.Cls T28.HC1 T28.Face T28.Face.K

theorem ve : vecs T.X b [0, 1, 2, 3] = true := by decide +kernel
theorem sS : chkS p (K.sum H) H rowS (vS b) = true := by decide +kernel
theorem sL : chkL p (K.sum H) H rowL (vL b) = true := by decide +kernel
theorem ou : outOK 567251933470833993071770667324028228809837418235547813055332893110634100784456014078204465673887768016738404766156377048665842149942362101665813667717893457711399398974403333260607303556174368618102720559063506014277553065062667880308951927318061097340410272771508755807405604864 283625966735416996535885333662014114404918709117773906527666446555317050392228007039102232836943884008369202383078188524332921074971181050832906833858946728855699699487201666630303651778087184309051360279531753007138776532531333940154475963659030548670205136385754377903702802432 p H [1202, 1484, 1766, 1907, 2048] [994, 1030, 1067] [944, 968, 1016] [947, 960, 966, 973, 1026] = true := by decide +kernel
theorem ok : C.OK where
  len := by decide
  side := ⟨by decide, sS, sL⟩
  out := outer_of ou
  lam := by decide +kernel
  vb := (vecs_sound ve).1
  vx := fun c hc o ho => (vecs_sound ve).2.1 c (by revert hc; revert c; decide) o (by revert ho; revert o; decide)
  edge := fun c hc o ho => (vecs_sound ve).2.2 c (by revert hc; revert c; decide) o (by revert ho; revert o; decide)
theorem hth : ThOK C th := th_ok (by decide +kernel)
theorem ord0 : orders B 3077 P O 1963 0 = true := by decide +kernel
theorem ord1 : orders B 3077 P O 2453 1963 = true := by decide +kernel
theorem ord2 : orders B 3077 P O 3785 4416 = true := by decide +kernel
theorem ord3 : orders B 3077 P O 2368 8201 = true := by decide +kernel
theorem ord : orders B 3077 P O 10569 0 = true :=
  orders_cut 0 1963 8606 ord0 (orders_cut 1963 2453 6153 ord1 (orders_cut 4416 3785 2368 ord2 (ord3) rfl) rfl) rfl
end T28.HC1.PB12k
