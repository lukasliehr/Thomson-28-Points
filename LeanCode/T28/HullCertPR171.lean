import T28.HullCertPR171S0
import T28.HullCertPR171S1
import T28.HullCertPR171S2
import T28.HullCertPR171S3
import T28.HullCertPR171S4
import T28.HullCertPR171S5
import T28.HullCertPR171S6
import T28.HullCertPR171S7
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T28.HC1.PR171
open T28.HC1 T28.Face T28.Face.K

theorem cuts : ∀ i < 86, RowCut F E W (T.D i) := by
  intro i hi
  rcases Nat.lt_or_ge i 1 with h0 | h0
  · exact ⟨Ga8c57608.p, 2034251, Ga8c57608.H, Ga8c57608.b, d0, X0, V0, 1249731901988958, ok0, allN_ex cut0 i (by omega) h0⟩
  rcases Nat.lt_or_ge i 2 with h1 | h1
  · exact ⟨Gd2b13fff.p, 2034250, Gd2b13fff.H, Gd2b13fff.b, d1, X1, V1, 1249538750731512, ok1, allN_ex cut1 i (by omega) h1⟩
  rcases Nat.lt_or_ge i 3 with h2 | h2
  · exact ⟨G98647f6e.p, 2022454, G98647f6e.H, G98647f6e.b, d2, X2, V2, 1250495392628128, ok2, allN_ex cut2 i (by omega) h2⟩
  rcases Nat.lt_or_ge i 4 with h3 | h3
  · exact ⟨G1ea36065.p, 2014741, G1ea36065.H, G1ea36065.b, d3, X3, V3, 1249683484182332, ok3, allN_ex cut3 i (by omega) h3⟩
  rcases Nat.lt_or_ge i 5 with h4 | h4
  · exact ⟨Gb46bd8bc.p, 2014595, Gb46bd8bc.H, Gb46bd8bc.b, d4, X4, V4, 1250235933830082, ok4, allN_ex cut4 i (by omega) h4⟩
  rcases Nat.lt_or_ge i 6 with h5 | h5
  · exact ⟨G3da48133.p, 2006729, G3da48133.H, G3da48133.b, d5, X5, V5, 1250149297989658, ok5, allN_ex cut5 i (by omega) h5⟩
  rcases Nat.lt_or_ge i 7 with h6 | h6
  · exact ⟨Gde8c6a36.p, 2018560, Gde8c6a36.H, Gde8c6a36.b, d6, X6, V6, 1249363174743176, ok6, allN_ex cut6 i (by omega) h6⟩
  rcases Nat.lt_or_ge i 8 with h7 | h7
  · exact ⟨G5497a7c2.p, 1991008, G5497a7c2.H, G5497a7c2.b, d7, X7, V7, 1253129303771908, ok7, allN_ex cut7 i (by omega) h7⟩
  rcases Nat.lt_or_ge i 9 with h8 | h8
  · exact ⟨G2303ee83.p, 2010663, G2303ee83.H, G2303ee83.b, d8, X8, V8, 1249598385414830, ok8, allN_ex cut8 i (by omega) h8⟩
  rcases Nat.lt_or_ge i 10 with h9 | h9
  · exact ⟨Gec4e4299.p, 1998865, Gec4e4299.H, Gec4e4299.b, d9, X9, V9, 1253125660617680, ok9, allN_ex cut9 i (by omega) h9⟩
  rcases Nat.lt_or_ge i 11 with h10 | h10
  · exact ⟨Gfe9cf2b1.p, 2006723, Gfe9cf2b1.H, Gfe9cf2b1.b, d10, X10, V10, 1251878255441572, ok10, allN_ex cut10 i (by omega) h10⟩
  rcases Nat.lt_or_ge i 12 with h11 | h11
  · exact ⟨G8eab4f48.p, 2014589, G8eab4f48.H, G8eab4f48.b, d11, X11, V11, 1249859616327654, ok11, allN_ex cut11 i (by omega) h11⟩
  rcases Nat.lt_or_ge i 13 with h12 | h12
  · exact ⟨Ge23630b1.p, 2004768, Ge23630b1.H, Ge23630b1.b, d12, X12, V12, 1249431139531872, ok12, allN_ex cut12 i (by omega) h12⟩
  rcases Nat.lt_or_ge i 14 with h13 | h13
  · exact ⟨G8300e2f8.p, 1998865, G8300e2f8.H, G8300e2f8.b, d13, X13, V13, 1248633466866838, ok13, allN_ex cut13 i (by omega) h13⟩
  rcases Nat.lt_or_ge i 15 with h14 | h14
  · exact ⟨G280ef311.p, 2006727, G280ef311.H, G280ef311.b, d14, X14, V14, 1249702387126476, ok14, allN_ex cut14 i (by omega) h14⟩
  rcases Nat.lt_or_ge i 16 with h15 | h15
  · exact ⟨Gee0886e3.p, 2010656, Gee0886e3.H, Gee0886e3.b, d15, X15, V15, 1250654761572562, ok15, allN_ex cut15 i (by omega) h15⟩
  rcases Nat.lt_or_ge i 17 with h16 | h16
  · exact ⟨G7ac6f6c5.p, 2002798, G7ac6f6c5.H, G7ac6f6c5.b, d16, X16, V16, 1249294667982476, ok16, allN_ex cut16 i (by omega) h16⟩
  rcases Nat.lt_or_ge i 18 with h17 | h17
  · exact ⟨G1843a55b.p, 1998866, G1843a55b.H, G1843a55b.b, d17, X17, V17, 1251778246555812, ok17, allN_ex cut17 i (by omega) h17⟩
  rcases Nat.lt_or_ge i 19 with h18 | h18
  · exact ⟨G87bee487.p, 1994948, G87bee487.H, G87bee487.b, d18, X18, V18, 1251608233526542, ok18, allN_ex cut18 i (by omega) h18⟩
  rcases Nat.lt_or_ge i 20 with h19 | h19
  · exact ⟨G09bb48de.p, 2008692, G09bb48de.H, G09bb48de.b, d19, X19, V19, 1249473127719974, ok19, allN_ex cut19 i (by omega) h19⟩
  rcases Nat.lt_or_ge i 21 with h20 | h20
  · exact ⟨Gf3238b27.p, 2010656, Gf3238b27.H, Gf3238b27.b, d20, X20, V20, 1249448641848928, ok20, allN_ex cut20 i (by omega) h20⟩
  rcases Nat.lt_or_ge i 22 with h21 | h21
  · exact ⟨G9cf5aa56.p, 2002796, G9cf5aa56.H, G9cf5aa56.b, d21, X21, V21, 1250112303070088, ok21, allN_ex cut21 i (by omega) h21⟩
  rcases Nat.lt_or_ge i 23 with h22 | h22
  · exact ⟨G3c2cc301.p, 1998870, G3c2cc301.H, G3c2cc301.b, d22, X22, V22, 1248693950229092, ok22, allN_ex cut22 i (by omega) h22⟩
  rcases Nat.lt_or_ge i 24 with h23 | h23
  · exact ⟨G7ae58562.p, 1996898, G7ae58562.H, G7ae58562.b, d23, X23, V23, 1253654722324154, ok23, allN_ex cut23 i (by omega) h23⟩
  rcases Nat.lt_or_ge i 25 with h24 | h24
  · exact ⟨Gf021e79d.p, 1998871, Gf021e79d.H, Gf021e79d.b, d24, X24, V24, 1247571077924608, ok24, allN_ex cut24 i (by omega) h24⟩
  rcases Nat.lt_or_ge i 26 with h25 | h25
  · exact ⟨Ga919334a.p, 2002794, Ga919334a.H, Ga919334a.b, d25, X25, V25, 1251579802475012, ok25, allN_ex cut25 i (by omega) h25⟩
  rcases Nat.lt_or_ge i 27 with h26 | h26
  · exact ⟨Ga5862818.p, 2004763, Ga5862818.H, Ga5862818.b, d26, X26, V26, 1249098750604652, ok26, allN_ex cut26 i (by omega) h26⟩
  rcases Nat.lt_or_ge i 28 with h27 | h27
  · exact ⟨Gd7343c6a.p, 1994933, Gd7343c6a.H, Gd7343c6a.b, d27, X27, V27, 1248801356733794, ok27, allN_ex cut27 i (by omega) h27⟩
  rcases Nat.lt_or_ge i 29 with h28 | h28
  · exact ⟨G70d190ca.p, 1998860, G70d190ca.H, G70d190ca.b, d28, X28, V28, 1251596118716520, ok28, allN_ex cut28 i (by omega) h28⟩
  rcases Nat.lt_or_ge i 30 with h29 | h29
  · exact ⟨G5c2cba05.p, 2008701, G5c2cba05.H, G5c2cba05.b, d29, X29, V29, 1248922670932226, ok29, allN_ex cut29 i (by omega) h29⟩
  rcases Nat.lt_or_ge i 31 with h30 | h30
  · exact ⟨G8b6d1a9f.p, 2006728, G8b6d1a9f.H, G8b6d1a9f.b, d30, X30, V30, 1248851641661606, ok30, allN_ex cut30 i (by omega) h30⟩
  rcases Nat.lt_or_ge i 32 with h31 | h31
  · exact ⟨G413baa0d.p, 1998871, G413baa0d.H, G413baa0d.b, d31, X31, V31, 1245952443121746, ok31, allN_ex cut31 i (by omega) h31⟩
  rcases Nat.lt_or_ge i 33 with h32 | h32
  · exact ⟨G44007dcf.p, 2002790, G44007dcf.H, G44007dcf.b, d32, X32, V32, 1251662322578594, ok32, allN_ex cut32 i (by omega) h32⟩
  rcases Nat.lt_or_ge i 34 with h33 | h33
  · exact ⟨G438dd6cc.p, 1987080, G438dd6cc.H, G438dd6cc.b, d33, X33, V33, 1247596315110554, ok33, allN_ex cut33 i (by omega) h33⟩
  rcases Nat.lt_or_ge i 35 with h34 | h34
  · exact ⟨G3e0be932.p, 2034249, G3e0be932.H, G3e0be932.b, d34, X34, V34, 1250805576743516, ok34, allN_ex cut34 i (by omega) h34⟩
  rcases Nat.lt_or_ge i 36 with h35 | h35
  · exact ⟨G22ed8e70.p, 2034251, G22ed8e70.H, G22ed8e70.b, d35, X35, V35, 1251297808477384, ok35, allN_ex cut35 i (by omega) h35⟩
  rcases Nat.lt_or_ge i 37 with h36 | h36
  · exact ⟨G510dd8b2.p, 2046043, G510dd8b2.H, G510dd8b2.b, d36, X36, V36, 1250400848987468, ok36, allN_ex cut36 i (by omega) h36⟩
  rcases Nat.lt_or_ge i 38 with h37 | h37
  · exact ⟨G9107b531.p, 2046043, G9107b531.H, G9107b531.b, d37, X37, V37, 1250623306408696, ok37, allN_ex cut37 i (by omega) h37⟩
  rcases Nat.lt_or_ge i 39 with h38 | h38
  · exact ⟨Gc9617be7.p, 2038184, Gc9617be7.H, Gc9617be7.b, d38, X38, V38, 1250158927963102, ok38, allN_ex cut38 i (by omega) h38⟩
  rcases Nat.lt_or_ge i 40 with h39 | h39
  · exact ⟨Gf8fcc3d2.p, 2042112, Gf8fcc3d2.H, Gf8fcc3d2.b, d39, X39, V39, 1250625519671440, ok39, allN_ex cut39 i (by omega) h39⟩
  rcases Nat.lt_or_ge i 41 with h40 | h40
  · exact ⟨Ga0adfded.p, 2026381, Ga0adfded.H, Ga0adfded.b, d40, X40, V40, 1250164075212706, ok40, allN_ex cut40 i (by omega) h40⟩
  rcases Nat.lt_or_ge i 42 with h41 | h41
  · exact ⟨G21d576d5.p, 2046042, G21d576d5.H, G21d576d5.b, d41, X41, V41, 1250129234870442, ok41, allN_ex cut41 i (by omega) h41⟩
  rcases Nat.lt_or_ge i 43 with h42 | h42
  · exact ⟨Gd6b5d9ba.p, 2018521, Gd6b5d9ba.H, Gd6b5d9ba.b, d42, X42, V42, 1250185492858802, ok42, allN_ex cut42 i (by omega) h42⟩
  rcases Nat.lt_or_ge i 44 with h43 | h43
  · exact ⟨G80db30d1.p, 2026388, G80db30d1.H, G80db30d1.b, d43, X43, V43, 1251407975436272, ok43, allN_ex cut43 i (by omega) h43⟩
  rcases Nat.lt_or_ge i 45 with h44 | h44
  · exact ⟨G70b9e074.p, 2034245, G70b9e074.H, G70b9e074.b, d44, X44, V44, 1251150174009340, ok44, allN_ex cut44 i (by omega) h44⟩
  rcases Nat.lt_or_ge i 46 with h45 | h45
  · exact ⟨G3ab0bf97.p, 2034251, G3ab0bf97.H, G3ab0bf97.b, d45, X45, V45, 1249754214207236, ok45, allN_ex cut45 i (by omega) h45⟩
  rcases Nat.lt_or_ge i 47 with h46 | h46
  · exact ⟨Ga53ad6f2.p, 2049972, Ga53ad6f2.H, Ga53ad6f2.b, d46, X46, V46, 1250868357041264, ok46, allN_ex cut46 i (by omega) h46⟩
  rcases Nat.lt_or_ge i 48 with h47 | h47
  · exact ⟨G76003fb5.p, 2042112, G76003fb5.H, G76003fb5.b, d47, X47, V47, 1250960436786420, ok47, allN_ex cut47 i (by omega) h47⟩
  rcases Nat.lt_or_ge i 49 with h48 | h48
  · exact ⟨Ge08395f6.p, 2034247, Ge08395f6.H, Ge08395f6.b, d48, X48, V48, 1251110761443042, ok48, allN_ex cut48 i (by omega) h48⟩
  rcases Nat.lt_or_ge i 50 with h49 | h49
  · exact ⟨G2f9a8e94.p, 2026386, G2f9a8e94.H, G2f9a8e94.b, d49, X49, V49, 1251252053485360, ok49, allN_ex cut49 i (by omega) h49⟩
  rcases Nat.lt_or_ge i 51 with h50 | h50
  · exact ⟨G7e0e014d.p, 2034246, G7e0e014d.H, G7e0e014d.b, d50, X50, V50, 1250927094368850, ok50, allN_ex cut50 i (by omega) h50⟩
  rcases Nat.lt_or_ge i 52 with h51 | h51
  · exact ⟨Gc5df0cd3.p, 2026386, Gc5df0cd3.H, Gc5df0cd3.b, d51, X51, V51, 1249212705241028, ok51, allN_ex cut51 i (by omega) h51⟩
  rcases Nat.lt_or_ge i 53 with h52 | h52
  · exact ⟨G1ab0d536.p, 2034248, G1ab0d536.H, G1ab0d536.b, d52, X52, V52, 1251252578945246, ok52, allN_ex cut52 i (by omega) h52⟩
  rcases Nat.lt_or_ge i 54 with h53 | h53
  · exact ⟨Gec9658fe.p, 2010652, Gec9658fe.H, Gec9658fe.b, d53, X53, V53, 1250470946084090, ok53, allN_ex cut53 i (by omega) h53⟩
  rcases Nat.lt_or_ge i 55 with h54 | h54
  · exact ⟨Gd63bff7c.p, 2022447, Gd63bff7c.H, Gd63bff7c.b, d54, X54, V54, 1250302217573104, ok54, allN_ex cut54 i (by omega) h54⟩
  rcases Nat.lt_or_ge i 56 with h55 | h55
  · exact ⟨G7c94729d.p, 2026384, G7c94729d.H, G7c94729d.b, d55, X55, V55, 1249607324106844, ok55, allN_ex cut55 i (by omega) h55⟩
  rcases Nat.lt_or_ge i 57 with h56 | h56
  · exact ⟨G6313f436.p, 2034243, G6313f436.H, G6313f436.b, d56, X56, V56, 1250801915991008, ok56, allN_ex cut56 i (by omega) h56⟩
  rcases Nat.lt_or_ge i 58 with h57 | h57
  · exact ⟨G8b88293c.p, 2042108, G8b88293c.H, G8b88293c.b, d57, X57, V57, 1250982105774698, ok57, allN_ex cut57 i (by omega) h57⟩
  rcases Nat.lt_or_ge i 59 with h58 | h58
  · exact ⟨G41494534.p, 2046042, G41494534.H, G41494534.b, d58, X58, V58, 1250627822777798, ok58, allN_ex cut58 i (by omega) h58⟩
  rcases Nat.lt_or_ge i 60 with h59 | h59
  · exact ⟨G2c44796e.p, 2034242, G2c44796e.H, G2c44796e.b, d59, X59, V59, 1250942207554196, ok59, allN_ex cut59 i (by omega) h59⟩
  rcases Nat.lt_or_ge i 61 with h60 | h60
  · exact ⟨G42cf2f8f.p, 2022452, G42cf2f8f.H, G42cf2f8f.b, d60, X60, V60, 1249242975512570, ok60, allN_ex cut60 i (by omega) h60⟩
  rcases Nat.lt_or_ge i 62 with h61 | h61
  · exact ⟨Gcf5465f7.p, 2042110, Gcf5465f7.H, Gcf5465f7.b, d61, X61, V61, 1249952497816158, ok61, allN_ex cut61 i (by omega) h61⟩
  rcases Nat.lt_or_ge i 63 with h62 | h62
  · exact ⟨G051f7cf9.p, 2046042, G051f7cf9.H, G051f7cf9.b, d62, X62, V62, 1250934903438622, ok62, allN_ex cut62 i (by omega) h62⟩
  rcases Nat.lt_or_ge i 64 with h63 | h63
  · exact ⟨G46cb0331.p, 2042109, G46cb0331.H, G46cb0331.b, d63, X63, V63, 1250790654598124, ok63, allN_ex cut63 i (by omega) h63⟩
  rcases Nat.lt_or_ge i 65 with h64 | h64
  · exact ⟨Gfc99e075.p, 2042109, Gfc99e075.H, Gfc99e075.b, d64, X64, V64, 1249631120298676, ok64, allN_ex cut64 i (by omega) h64⟩
  rcases Nat.lt_or_ge i 66 with h65 | h65
  · exact ⟨G37280b6f.p, 2049972, G37280b6f.H, G37280b6f.b, d65, X65, V65, 1250635156664568, ok65, allN_ex cut65 i (by omega) h65⟩
  rcases Nat.lt_or_ge i 67 with h66 | h66
  · exact ⟨G941c9e25.p, 2042107, G941c9e25.H, G941c9e25.b, d66, X66, V66, 1251104100049492, ok66, allN_ex cut66 i (by omega) h66⟩
  rcases Nat.lt_or_ge i 68 with h67 | h67
  · exact ⟨G7cf28287.p, 2034245, G7cf28287.H, G7cf28287.b, d67, X67, V67, 1251159837444534, ok67, allN_ex cut67 i (by omega) h67⟩
  rcases Nat.lt_or_ge i 69 with h68 | h68
  · exact ⟨Gad610f6e.p, 2038177, Gad610f6e.H, Gad610f6e.b, d68, X68, V68, 1250979615622432, ok68, allN_ex cut68 i (by omega) h68⟩
  rcases Nat.lt_or_ge i 70 with h69 | h69
  · exact ⟨G65606f16.p, 2034246, G65606f16.H, G65606f16.b, d69, X69, V69, 1250227995206018, ok69, allN_ex cut69 i (by omega) h69⟩
  rcases Nat.lt_or_ge i 71 with h70 | h70
  · exact ⟨Gbd8f4133.p, 2042108, Gbd8f4133.H, Gbd8f4133.b, d70, X70, V70, 1250813323570478, ok70, allN_ex cut70 i (by omega) h70⟩
  rcases Nat.lt_or_ge i 72 with h71 | h71
  · exact ⟨G5034a5a7.p, 2030316, G5034a5a7.H, G5034a5a7.b, d71, X71, V71, 1249574250099920, ok71, allN_ex cut71 i (by omega) h71⟩
  rcases Nat.lt_or_ge i 73 with h72 | h72
  · exact ⟨Gc4a40f96.p, 2042110, Gc4a40f96.H, Gc4a40f96.b, d72, X72, V72, 1251409251043780, ok72, allN_ex cut72 i (by omega) h72⟩
  rcases Nat.lt_or_ge i 74 with h73 | h73
  · exact ⟨G6cc3066d.p, 2026383, G6cc3066d.H, G6cc3066d.b, d73, X73, V73, 1250892649217998, ok73, allN_ex cut73 i (by omega) h73⟩
  rcases Nat.lt_or_ge i 75 with h74 | h74
  · exact ⟨G304c6a39.p, 2010675, G304c6a39.H, G304c6a39.b, d74, X74, V74, 1249845890504718, ok74, allN_ex cut74 i (by omega) h74⟩
  rcases Nat.lt_or_ge i 76 with h75 | h75
  · exact ⟨Gda86f9da.p, 2026381, Gda86f9da.H, Gda86f9da.b, d75, X75, V75, 1252052264557188, ok75, allN_ex cut75 i (by omega) h75⟩
  rcases Nat.lt_or_ge i 77 with h76 | h76
  · exact ⟨Ga74d6130.p, 2034243, Ga74d6130.H, Ga74d6130.b, d76, X76, V76, 1250457809261006, ok76, allN_ex cut76 i (by omega) h76⟩
  rcases Nat.lt_or_ge i 78 with h77 | h77
  · exact ⟨Gdf3c39a7.p, 2042108, Gdf3c39a7.H, Gdf3c39a7.b, d77, X77, V77, 1250101688713426, ok77, allN_ex cut77 i (by omega) h77⟩
  rcases Nat.lt_or_ge i 79 with h78 | h78
  · exact ⟨G814d94b7.p, 2042112, G814d94b7.H, G814d94b7.b, d78, X78, V78, 1250004131390472, ok78, allN_ex cut78 i (by omega) h78⟩
  rcases Nat.lt_or_ge i 80 with h79 | h79
  · exact ⟨G1e42d158.p, 2042107, G1e42d158.H, G1e42d158.b, d79, X79, V79, 1249939649447660, ok79, allN_ex cut79 i (by omega) h79⟩
  rcases Nat.lt_or_ge i 81 with h80 | h80
  · exact ⟨G51199e27.p, 2049970, G51199e27.H, G51199e27.b, d80, X80, V80, 1250101465863974, ok80, allN_ex cut80 i (by omega) h80⟩
  rcases Nat.lt_or_ge i 82 with h81 | h81
  · exact ⟨G8c4fa2ef.p, 2042108, G8c4fa2ef.H, G8c4fa2ef.b, d81, X81, V81, 1249593626722136, ok81, allN_ex cut81 i (by omega) h81⟩
  rcases Nat.lt_or_ge i 83 with h82 | h82
  · exact ⟨Gcaa42314.p, 2042105, Gcaa42314.H, Gcaa42314.b, d82, X82, V82, 1249328997312392, ok82, allN_ex cut82 i (by omega) h82⟩
  rcases Nat.lt_or_ge i 84 with h83 | h83
  · exact ⟨G67448eb2.p, 2042109, G67448eb2.H, G67448eb2.b, d83, X83, V83, 1249550905952870, ok83, allN_ex cut83 i (by omega) h83⟩
  rcases Nat.lt_or_ge i 85 with h84 | h84
  · exact ⟨G0bf5b9db.p, 2049970, G0bf5b9db.H, G0bf5b9db.b, d84, X84, V84, 1250086501709790, ok84, allN_ex cut84 i (by omega) h84⟩
  rcases Nat.lt_or_ge i 86 with h85 | h85
  · exact ⟨G88addd0d.p, 2042105, G88addd0d.H, G88addd0d.b, d85, X85, V85, 1249704698239098, ok85, allN_ex cut85 i (by omega) h85⟩
  omega
/-- the long edges of a minimizer with the hull `row171` -/
theorem list (h07 : Known) : RowList T28.One.R171.adj es K := row_list h07 (T := T) rd rfl rfl rfl cuts auts ht
end T28.HC1.PR171
#print axioms T28.HC1.PR171.list
