import T28.HullCertPR219S0
import T28.HullCertPR219S1
import T28.HullCertPR219S2
import T28.HullCertPR219S3
import T28.HullCertPR219S4
import T28.HullCertPR219S5
import T28.HullCertPR219S6
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T28.HC1.PR219
open T28.HC1 T28.Face T28.Face.K

theorem cuts : ∀ i < 76, RowCut F E W (T.D i) := by
  intro i hi
  rcases Nat.lt_or_ge i 1 with h0 | h0
  · exact ⟨G1799d8fc.p, 2034249, G1799d8fc.H, G1799d8fc.b, d0, X0, V0, 1251059583369326, ok0, allN_ex cut0 i (by omega) h0⟩
  rcases Nat.lt_or_ge i 2 with h1 | h1
  · exact ⟨G31ade4db.p, 2042110, G31ade4db.H, G31ade4db.b, d1, X1, V1, 1250461677497224, ok1, allN_ex cut1 i (by omega) h1⟩
  rcases Nat.lt_or_ge i 3 with h2 | h2
  · exact ⟨Ge8282fd4.p, 2018523, Ge8282fd4.H, Ge8282fd4.b, d2, X2, V2, 1251711431827566, ok2, allN_ex cut2 i (by omega) h2⟩
  rcases Nat.lt_or_ge i 4 with h3 | h3
  · exact ⟨G4faebfe3.p, 2026600, G4faebfe3.H, G4faebfe3.b, d3, X3, V3, 1249842753652300, ok3, allN_ex cut3 i (by omega) h3⟩
  rcases Nat.lt_or_ge i 5 with h4 | h4
  · exact ⟨Gc922978e.p, 2034247, Gc922978e.H, Gc922978e.b, d4, X4, V4, 1250178514379742, ok4, allN_ex cut4 i (by omega) h4⟩
  rcases Nat.lt_or_ge i 6 with h5 | h5
  · exact ⟨G1adc0f55.p, 2022456, G1adc0f55.H, G1adc0f55.b, d5, X5, V5, 1250723828211210, ok5, allN_ex cut5 i (by omega) h5⟩
  rcases Nat.lt_or_ge i 7 with h6 | h6
  · exact ⟨G7a24068b.p, 2026386, G7a24068b.H, G7a24068b.b, d6, X6, V6, 1250006284852342, ok6, allN_ex cut6 i (by omega) h6⟩
  rcases Nat.lt_or_ge i 8 with h7 | h7
  · exact ⟨Gb689e71e.p, 2026388, Gb689e71e.H, Gb689e71e.b, d7, X7, V7, 1250426357027466, ok7, allN_ex cut7 i (by omega) h7⟩
  rcases Nat.lt_or_ge i 9 with h8 | h8
  · exact ⟨G4ed0682e.p, 2034247, G4ed0682e.H, G4ed0682e.b, d8, X8, V8, 1250412092145590, ok8, allN_ex cut8 i (by omega) h8⟩
  rcases Nat.lt_or_ge i 10 with h9 | h9
  · exact ⟨G2c1c284e.p, 2022460, G2c1c284e.H, G2c1c284e.b, d9, X9, V9, 1249187121652382, ok9, allN_ex cut9 i (by omega) h9⟩
  rcases Nat.lt_or_ge i 11 with h10 | h10
  · exact ⟨G5e42528e.p, 2038175, G5e42528e.H, G5e42528e.b, d10, X10, V10, 1250973919698520, ok10, allN_ex cut10 i (by omega) h10⟩
  rcases Nat.lt_or_ge i 12 with h11 | h11
  · exact ⟨G5f66c85d.p, 2026384, G5f66c85d.H, G5f66c85d.b, d11, X11, V11, 1250348100227628, ok11, allN_ex cut11 i (by omega) h11⟩
  rcases Nat.lt_or_ge i 13 with h12 | h12
  · exact ⟨G0462d65a.p, 2026385, G0462d65a.H, G0462d65a.b, d12, X12, V12, 1249094607426564, ok12, allN_ex cut12 i (by omega) h12⟩
  rcases Nat.lt_or_ge i 14 with h13 | h13
  · exact ⟨G28bdd46a.p, 2026394, G28bdd46a.H, G28bdd46a.b, d13, X13, V13, 1249476479365894, ok13, allN_ex cut13 i (by omega) h13⟩
  rcases Nat.lt_or_ge i 15 with h14 | h14
  · exact ⟨Ge08f515f.p, 2018529, Ge08f515f.H, Ge08f515f.b, d14, X14, V14, 1251440488144528, ok14, allN_ex cut14 i (by omega) h14⟩
  rcases Nat.lt_or_ge i 16 with h15 | h15
  · exact ⟨Ga3fc533f.p, 2018520, Ga3fc533f.H, Ga3fc533f.b, d15, X15, V15, 1251681810783330, ok15, allN_ex cut15 i (by omega) h15⟩
  rcases Nat.lt_or_ge i 17 with h16 | h16
  · exact ⟨Ge51d6106.p, 2018519, Ge51d6106.H, Ge51d6106.b, d16, X16, V16, 1251928406019434, ok16, allN_ex cut16 i (by omega) h16⟩
  rcases Nat.lt_or_ge i 18 with h17 | h17
  · exact ⟨Gdf56b721.p, 2030318, Gdf56b721.H, Gdf56b721.b, d17, X17, V17, 1249402164499730, ok17, allN_ex cut17 i (by omega) h17⟩
  rcases Nat.lt_or_ge i 19 with h18 | h18
  · exact ⟨G994b5514.p, 2030414, G994b5514.H, G994b5514.b, d18, X18, V18, 1249104751234434, ok18, allN_ex cut18 i (by omega) h18⟩
  rcases Nat.lt_or_ge i 20 with h19 | h19
  · exact ⟨Ge7ef68e8.p, 2019619, Ge7ef68e8.H, Ge7ef68e8.b, d19, X19, V19, 1251274900228874, ok19, allN_ex cut19 i (by omega) h19⟩
  rcases Nat.lt_or_ge i 21 with h20 | h20
  · exact ⟨G9ba3baaa.p, 2010840, G9ba3baaa.H, G9ba3baaa.b, d20, X20, V20, 1252678930653440, ok20, allN_ex cut20 i (by omega) h20⟩
  rcases Nat.lt_or_ge i 22 with h21 | h21
  · exact ⟨G34f67c03.p, 2030319, G34f67c03.H, G34f67c03.b, d21, X21, V21, 1249925625766534, ok21, allN_ex cut21 i (by omega) h21⟩
  rcases Nat.lt_or_ge i 23 with h22 | h22
  · exact ⟨G0240c936.p, 2030321, G0240c936.H, G0240c936.b, d22, X22, V22, 1248803523582226, ok22, allN_ex cut22 i (by omega) h22⟩
  rcases Nat.lt_or_ge i 24 with h23 | h23
  · exact ⟨Ga486b7d2.p, 2008422, Ga486b7d2.H, Ga486b7d2.b, d23, X23, V23, 1250417137026830, ok23, allN_ex cut23 i (by omega) h23⟩
  rcases Nat.lt_or_ge i 25 with h24 | h24
  · exact ⟨G0d076a34.p, 2010212, G0d076a34.H, G0d076a34.b, d24, X24, V24, 1249073164132160, ok24, allN_ex cut24 i (by omega) h24⟩
  rcases Nat.lt_or_ge i 26 with h25 | h25
  · exact ⟨G738f2192.p, 1994943, G738f2192.H, G738f2192.b, d25, X25, V25, 1248689015906370, ok25, allN_ex cut25 i (by omega) h25⟩
  rcases Nat.lt_or_ge i 27 with h26 | h26
  · exact ⟨G018d3c29.p, 2049975, G018d3c29.H, G018d3c29.b, d26, X26, V26, 1250214602707500, ok26, allN_ex cut26 i (by omega) h26⟩
  rcases Nat.lt_or_ge i 28 with h27 | h27
  · exact ⟨G1cd55683.p, 2026413, G1cd55683.H, G1cd55683.b, d27, X27, V27, 1248325178831076, ok27, allN_ex cut27 i (by omega) h27⟩
  rcases Nat.lt_or_ge i 29 with h28 | h28
  · exact ⟨G127aa5f4.p, 2042111, G127aa5f4.H, G127aa5f4.b, d28, X28, V28, 1250769304120220, ok28, allN_ex cut28 i (by omega) h28⟩
  rcases Nat.lt_or_ge i 30 with h29 | h29
  · exact ⟨Ga4bf4cd3.p, 2049970, Ga4bf4cd3.H, Ga4bf4cd3.b, d29, X29, V29, 1250110134175430, ok29, allN_ex cut29 i (by omega) h29⟩
  rcases Nat.lt_or_ge i 31 with h30 | h30
  · exact ⟨G0ad07880.p, 2034246, G0ad07880.H, G0ad07880.b, d30, X30, V30, 1251327120092304, ok30, allN_ex cut30 i (by omega) h30⟩
  rcases Nat.lt_or_ge i 32 with h31 | h31
  · exact ⟨G14f5b050.p, 2034259, G14f5b050.H, G14f5b050.b, d31, X31, V31, 1249085356387984, ok31, allN_ex cut31 i (by omega) h31⟩
  rcases Nat.lt_or_ge i 33 with h32 | h32
  · exact ⟨G6d69743a.p, 2034248, G6d69743a.H, G6d69743a.b, d32, X32, V32, 1250509852907920, ok32, allN_ex cut32 i (by omega) h32⟩
  rcases Nat.lt_or_ge i 34 with h33 | h33
  · exact ⟨G0ca76df5.p, 2026386, G0ca76df5.H, G0ca76df5.b, d33, X33, V33, 1250795497752874, ok33, allN_ex cut33 i (by omega) h33⟩
  rcases Nat.lt_or_ge i 35 with h34 | h34
  · exact ⟨Gb02489f5.p, 2049975, Gb02489f5.H, Gb02489f5.b, d34, X34, V34, 1250300705382942, ok34, allN_ex cut34 i (by omega) h34⟩
  rcases Nat.lt_or_ge i 36 with h35 | h35
  · exact ⟨Gbaa70625.p, 2034245, Gbaa70625.H, Gbaa70625.b, d35, X35, V35, 1250604307526500, ok35, allN_ex cut35 i (by omega) h35⟩
  rcases Nat.lt_or_ge i 37 with h36 | h36
  · exact ⟨Gbd43eebc.p, 2034246, Gbd43eebc.H, Gbd43eebc.b, d36, X36, V36, 1251505762436912, ok36, allN_ex cut36 i (by omega) h36⟩
  rcases Nat.lt_or_ge i 38 with h37 | h37
  · exact ⟨G61ba4477.p, 2018527, G61ba4477.H, G61ba4477.b, d37, X37, V37, 1247998320353354, ok37, allN_ex cut37 i (by omega) h37⟩
  rcases Nat.lt_or_ge i 39 with h38 | h38
  · exact ⟨G7c4abc2c.p, 2026384, G7c4abc2c.H, G7c4abc2c.b, d38, X38, V38, 1251620844763852, ok38, allN_ex cut38 i (by omega) h38⟩
  rcases Nat.lt_or_ge i 40 with h39 | h39
  · exact ⟨Gda1519e5.p, 2034248, Gda1519e5.H, Gda1519e5.b, d39, X39, V39, 1249254825806214, ok39, allN_ex cut39 i (by omega) h39⟩
  rcases Nat.lt_or_ge i 41 with h40 | h40
  · exact ⟨Gb61242f9.p, 2038178, Gb61242f9.H, Gb61242f9.b, d40, X40, V40, 1250726711979468, ok40, allN_ex cut40 i (by omega) h40⟩
  rcases Nat.lt_or_ge i 42 with h41 | h41
  · exact ⟨G7d2ecdf5.p, 2034249, G7d2ecdf5.H, G7d2ecdf5.b, d41, X41, V41, 1250574918350166, ok41, allN_ex cut41 i (by omega) h41⟩
  rcases Nat.lt_or_ge i 43 with h42 | h42
  · exact ⟨Gd0a75218.p, 2034263, Gd0a75218.H, Gd0a75218.b, d42, X42, V42, 1249066526798492, ok42, allN_ex cut42 i (by omega) h42⟩
  rcases Nat.lt_or_ge i 44 with h43 | h43
  · exact ⟨G1c33c888.p, 2042106, G1c33c888.H, G1c33c888.b, d43, X43, V43, 1250156061222092, ok43, allN_ex cut43 i (by omega) h43⟩
  rcases Nat.lt_or_ge i 45 with h44 | h44
  · exact ⟨G80417698.p, 2049973, G80417698.H, G80417698.b, d44, X44, V44, 1250182194187104, ok44, allN_ex cut44 i (by omega) h44⟩
  rcases Nat.lt_or_ge i 46 with h45 | h45
  · exact ⟨G1813e5e0.p, 2034244, G1813e5e0.H, G1813e5e0.b, d45, X45, V45, 1251139815153000, ok45, allN_ex cut45 i (by omega) h45⟩
  rcases Nat.lt_or_ge i 47 with h46 | h46
  · exact ⟨G30be505b.p, 2042110, G30be505b.H, G30be505b.b, d46, X46, V46, 1249785190322014, ok46, allN_ex cut46 i (by omega) h46⟩
  rcases Nat.lt_or_ge i 48 with h47 | h47
  · exact ⟨G4a40e15f.p, 2042106, G4a40e15f.H, G4a40e15f.b, d47, X47, V47, 1250742943442394, ok47, allN_ex cut47 i (by omega) h47⟩
  rcases Nat.lt_or_ge i 49 with h48 | h48
  · exact ⟨Ge2b26643.p, 2034246, Ge2b26643.H, Ge2b26643.b, d48, X48, V48, 1250027902405782, ok48, allN_ex cut48 i (by omega) h48⟩
  rcases Nat.lt_or_ge i 50 with h49 | h49
  · exact ⟨Gbac09b42.p, 2049972, Gbac09b42.H, Gbac09b42.b, d49, X49, V49, 1250895977013714, ok49, allN_ex cut49 i (by omega) h49⟩
  rcases Nat.lt_or_ge i 51 with h50 | h50
  · exact ⟨G5d4e4ebb.p, 2042111, G5d4e4ebb.H, G5d4e4ebb.b, d50, X50, V50, 1251002896990766, ok50, allN_ex cut50 i (by omega) h50⟩
  rcases Nat.lt_or_ge i 52 with h51 | h51
  · exact ⟨Gd1d1325e.p, 2049972, Gd1d1325e.H, Gd1d1325e.b, d51, X51, V51, 1250975556986998, ok51, allN_ex cut51 i (by omega) h51⟩
  rcases Nat.lt_or_ge i 53 with h52 | h52
  · exact ⟨G4a28d95a.p, 2026380, G4a28d95a.H, G4a28d95a.b, d52, X52, V52, 1250612179681966, ok52, allN_ex cut52 i (by omega) h52⟩
  rcases Nat.lt_or_ge i 54 with h53 | h53
  · exact ⟨G1998279b.p, 2049974, G1998279b.H, G1998279b.b, d53, X53, V53, 1251337154809024, ok53, allN_ex cut53 i (by omega) h53⟩
  rcases Nat.lt_or_ge i 55 with h54 | h54
  · exact ⟨G053b27cf.p, 2049971, G053b27cf.H, G053b27cf.b, d54, X54, V54, 1250549866210564, ok54, allN_ex cut54 i (by omega) h54⟩
  rcases Nat.lt_or_ge i 56 with h55 | h55
  · exact ⟨Gfa73b89a.p, 2049970, Gfa73b89a.H, Gfa73b89a.b, d55, X55, V55, 1250379546457660, ok55, allN_ex cut55 i (by omega) h55⟩
  rcases Nat.lt_or_ge i 57 with h56 | h56
  · exact ⟨Gfb299985.p, 2049969, Gfb299985.H, Gfb299985.b, d56, X56, V56, 1250152314258830, ok56, allN_ex cut56 i (by omega) h56⟩
  rcases Nat.lt_or_ge i 58 with h57 | h57
  · exact ⟨Gb360d7a2.p, 2042111, Gb360d7a2.H, Gb360d7a2.b, d57, X57, V57, 1250106029205610, ok57, allN_ex cut57 i (by omega) h57⟩
  rcases Nat.lt_or_ge i 59 with h58 | h58
  · exact ⟨G9fe72f54.p, 2018520, G9fe72f54.H, G9fe72f54.b, d58, X58, V58, 1252651919393626, ok58, allN_ex cut58 i (by omega) h58⟩
  rcases Nat.lt_or_ge i 60 with h59 | h59
  · exact ⟨Gebd018b6.p, 2026404, Gebd018b6.H, Gebd018b6.b, d59, X59, V59, 1249167402239620, ok59, allN_ex cut59 i (by omega) h59⟩
  rcases Nat.lt_or_ge i 61 with h60 | h60
  · exact ⟨G59750e76.p, 2042106, G59750e76.H, G59750e76.b, d60, X60, V60, 1252042612617072, ok60, allN_ex cut60 i (by omega) h60⟩
  rcases Nat.lt_or_ge i 62 with h61 | h61
  · exact ⟨Gd36ed677.p, 2026381, Gd36ed677.H, Gd36ed677.b, d61, X61, V61, 1250176991534208, ok61, allN_ex cut61 i (by omega) h61⟩
  rcases Nat.lt_or_ge i 63 with h62 | h62
  · exact ⟨G6c7ba06d.p, 2049970, G6c7ba06d.H, G6c7ba06d.b, d62, X62, V62, 1250033464032230, ok62, allN_ex cut62 i (by omega) h62⟩
  rcases Nat.lt_or_ge i 64 with h63 | h63
  · exact ⟨G2d151018.p, 2034245, G2d151018.H, G2d151018.b, d63, X63, V63, 1251265938175746, ok63, allN_ex cut63 i (by omega) h63⟩
  rcases Nat.lt_or_ge i 65 with h64 | h64
  · exact ⟨G04f5c991.p, 2034245, G04f5c991.H, G04f5c991.b, d64, X64, V64, 1250472606215346, ok64, allN_ex cut64 i (by omega) h64⟩
  rcases Nat.lt_or_ge i 66 with h65 | h65
  · exact ⟨G6ca372d5.p, 2049972, G6ca372d5.H, G6ca372d5.b, d65, X65, V65, 1250477146898234, ok65, allN_ex cut65 i (by omega) h65⟩
  rcases Nat.lt_or_ge i 67 with h66 | h66
  · exact ⟨Gb357f608.p, 2049970, Gb357f608.H, Gb357f608.b, d66, X66, V66, 1250602195072044, ok66, allN_ex cut66 i (by omega) h66⟩
  rcases Nat.lt_or_ge i 68 with h67 | h67
  · exact ⟨Gec769aa1.p, 2049973, Gec769aa1.H, Gec769aa1.b, d67, X67, V67, 1250742127563134, ok67, allN_ex cut67 i (by omega) h67⟩
  rcases Nat.lt_or_ge i 69 with h68 | h68
  · exact ⟨Ga3636601.p, 2034242, Ga3636601.H, Ga3636601.b, d68, X68, V68, 1250158806622792, ok68, allN_ex cut68 i (by omega) h68⟩
  rcases Nat.lt_or_ge i 70 with h69 | h69
  · exact ⟨G23ed8494.p, 2026379, G23ed8494.H, G23ed8494.b, d69, X69, V69, 1250120202615434, ok69, allN_ex cut69 i (by omega) h69⟩
  rcases Nat.lt_or_ge i 71 with h70 | h70
  · exact ⟨Gc2d281a6.p, 2042107, Gc2d281a6.H, Gc2d281a6.b, d70, X70, V70, 1250434794363296, ok70, allN_ex cut70 i (by omega) h70⟩
  rcases Nat.lt_or_ge i 72 with h71 | h71
  · exact ⟨G5bf38ff3.p, 2042109, G5bf38ff3.H, G5bf38ff3.b, d71, X71, V71, 1250107158472084, ok71, allN_ex cut71 i (by omega) h71⟩
  rcases Nat.lt_or_ge i 73 with h72 | h72
  · exact ⟨G169285ce.p, 2026381, G169285ce.H, G169285ce.b, d72, X72, V72, 1249966273841596, ok72, allN_ex cut72 i (by omega) h72⟩
  rcases Nat.lt_or_ge i 74 with h73 | h73
  · exact ⟨G204e4415.p, 2042107, G204e4415.H, G204e4415.b, d73, X73, V73, 1249741342545664, ok73, allN_ex cut73 i (by omega) h73⟩
  rcases Nat.lt_or_ge i 75 with h74 | h74
  · exact ⟨G63dff6f9.p, 2018519, G63dff6f9.H, G63dff6f9.b, d74, X74, V74, 1249828735611214, ok74, allN_ex cut74 i (by omega) h74⟩
  rcases Nat.lt_or_ge i 76 with h75 | h75
  · exact ⟨G0b5d2519.p, 2042105, G0b5d2519.H, G0b5d2519.b, d75, X75, V75, 1250436707652548, ok75, allN_ex cut75 i (by omega) h75⟩
  omega
/-- the long edges of a minimizer with the hull `row219` -/
theorem list (h07 : Known) : RowList T28.One.R219.adj es K := row_list h07 (T := T) rd rfl rfl rfl cuts auts ht
end T28.HC1.PR219
#print axioms T28.HC1.PR219.list
