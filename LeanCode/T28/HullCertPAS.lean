import T28.HullCertPAD
import T28.FaceOuter
import T28.GenClose
import T28.HullCertPUse
import T28.SplitOrd
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T28.HC1.PA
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
theorem ord0 : orders B 11268 P O 497 0 = true := by decide +kernel
theorem ord1 : orders B 11268 P O 503 497 = true := by decide +kernel
theorem ord2 : orders B 11268 P O 509 1000 = true := by decide +kernel
theorem ord3 : orders B 11268 P O 515 1509 = true := by decide +kernel
theorem ord4 : orders B 11268 P O 522 2024 = true := by decide +kernel
theorem ord5 : orders B 11268 P O 528 2546 = true := by decide +kernel
theorem ord6 : orders B 11268 P O 535 3074 = true := by decide +kernel
theorem ord7 : orders B 11268 P O 543 3609 = true := by decide +kernel
theorem ord8 : orders B 11268 P O 550 4152 = true := by decide +kernel
theorem ord9 : orders B 11268 P O 558 4702 = true := by decide +kernel
theorem ord10 : orders B 11268 P O 566 5260 = true := by decide +kernel
theorem ord11 : orders B 11268 P O 575 5826 = true := by decide +kernel
theorem ord12 : orders B 11268 P O 584 6401 = true := by decide +kernel
theorem ord13 : orders B 11268 P O 593 6985 = true := by decide +kernel
theorem ord14 : orders B 11268 P O 603 7578 = true := by decide +kernel
theorem ord15 : orders B 11268 P O 613 8181 = true := by decide +kernel
theorem ord16 : orders B 11268 P O 624 8794 = true := by decide +kernel
theorem ord17 : orders B 11268 P O 636 9418 = true := by decide +kernel
theorem ord18 : orders B 11268 P O 648 10054 = true := by decide +kernel
theorem ord19 : orders B 11268 P O 661 10702 = true := by decide +kernel
theorem ord20 : orders B 11268 P O 674 11363 = true := by decide +kernel
theorem ord21 : orders B 11268 P O 689 12037 = true := by decide +kernel
theorem ord22 : orders B 11268 P O 705 12726 = true := by decide +kernel
theorem ord23 : orders B 11268 P O 721 13431 = true := by decide +kernel
theorem ord24 : orders B 11268 P O 739 14152 = true := by decide +kernel
theorem ord25 : orders B 11268 P O 758 14891 = true := by decide +kernel
theorem ord26 : orders B 11268 P O 779 15649 = true := by decide +kernel
theorem ord27 : orders B 11268 P O 802 16428 = true := by decide +kernel
theorem ord28 : orders B 11268 P O 827 17230 = true := by decide +kernel
theorem ord29 : orders B 11268 P O 854 18057 = true := by decide +kernel
theorem ord30 : orders B 11268 P O 885 18911 = true := by decide +kernel
theorem ord31 : orders B 11268 P O 918 19796 = true := by decide +kernel
theorem ord32 : orders B 11268 P O 956 20714 = true := by decide +kernel
theorem ord33 : orders B 11268 P O 999 21670 = true := by decide +kernel
theorem ord34 : orders B 11268 P O 1049 22669 = true := by decide +kernel
theorem ord35 : orders B 11268 P O 1106 23718 = true := by decide +kernel
theorem ord36 : orders B 11268 P O 1174 24824 = true := by decide +kernel
theorem ord37 : orders B 11268 P O 1257 25998 = true := by decide +kernel
theorem ord38 : orders B 11268 P O 1360 27255 = true := by decide +kernel
theorem ord39 : orders B 11268 P O 1493 28615 = true := by decide +kernel
theorem ord40 : orders B 11268 P O 1676 30108 = true := by decide +kernel
theorem ord41 : orders B 11268 P O 1948 31784 = true := by decide +kernel
theorem ord42 : orders B 11268 P O 2423 33732 = true := by decide +kernel
theorem ord43 : orders B 11268 P O 2448 36155 = true := by decide +kernel
theorem ord : orders B 11268 P O 38603 0 = true :=
  orders_cut 0 497 38106 ord0 (orders_cut 497 503 37603 ord1 (orders_cut 1000 509 37094 ord2 (orders_cut 1509 515 36579 ord3 (orders_cut 2024 522 36057 ord4 (orders_cut 2546 528 35529 ord5 (orders_cut 3074 535 34994 ord6 (orders_cut 3609 543 34451 ord7 (orders_cut 4152 550 33901 ord8 (orders_cut 4702 558 33343 ord9 (orders_cut 5260 566 32777 ord10 (orders_cut 5826 575 32202 ord11 (orders_cut 6401 584 31618 ord12 (orders_cut 6985 593 31025 ord13 (orders_cut 7578 603 30422 ord14 (orders_cut 8181 613 29809 ord15 (orders_cut 8794 624 29185 ord16 (orders_cut 9418 636 28549 ord17 (orders_cut 10054 648 27901 ord18 (orders_cut 10702 661 27240 ord19 (orders_cut 11363 674 26566 ord20 (orders_cut 12037 689 25877 ord21 (orders_cut 12726 705 25172 ord22 (orders_cut 13431 721 24451 ord23 (orders_cut 14152 739 23712 ord24 (orders_cut 14891 758 22954 ord25 (orders_cut 15649 779 22175 ord26 (orders_cut 16428 802 21373 ord27 (orders_cut 17230 827 20546 ord28 (orders_cut 18057 854 19692 ord29 (orders_cut 18911 885 18807 ord30 (orders_cut 19796 918 17889 ord31 (orders_cut 20714 956 16933 ord32 (orders_cut 21670 999 15934 ord33 (orders_cut 22669 1049 14885 ord34 (orders_cut 23718 1106 13779 ord35 (orders_cut 24824 1174 12605 ord36 (orders_cut 25998 1257 11348 ord37 (orders_cut 27255 1360 9988 ord38 (orders_cut 28615 1493 8495 ord39 (orders_cut 30108 1676 6819 ord40 (orders_cut 31784 1948 4871 ord41 (orders_cut 33732 2423 2448 ord42 (ord43) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl
end T28.HC1.PA
