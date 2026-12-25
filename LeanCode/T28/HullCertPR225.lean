import T28.HullCertPR225S0
import T28.HullCertPR225S1
import T28.HullCertPR225S2
import T28.HullCertPR225S3
import T28.HullCertPR225S4
import T28.HullCertPR225S5
import T28.HullCertPR225S6
import T28.HullCertPR225S7
import T28.HullCertPR225S8
import T28.HullCertPR225S9
import T28.HullCertPR225S10
import T28.HullCertPR225S11
import T28.HullCertPR225S12
import T28.HullCertPR225S13
import T28.HullCertPR225S14
import T28.HullCertPR225S15
import T28.HullCertPR225S16
import T28.HullCertPR225S17
import T28.HullCertPR225S18
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T28.HC1.PR225
open T28.HC1 T28.Face T28.Face.K

theorem cuts : ∀ i < 224, RowCut F E W (T.D i) := by
  intro i hi
  rcases Nat.lt_or_ge i 1 with h0 | h0
  · exact ⟨G981f85fa.p, 2030315, G981f85fa.H, G981f85fa.b, d0, X0, V0, 1251640416443672, ok0, allN_ex cut0 i (by omega) h0⟩
  rcases Nat.lt_or_ge i 2 with h1 | h1
  · exact ⟨G37c01f05.p, 2030319, G37c01f05.H, G37c01f05.b, d1, X1, V1, 1250096414004910, ok1, allN_ex cut1 i (by omega) h1⟩
  rcases Nat.lt_or_ge i 3 with h2 | h2
  · exact ⟨Gd058f7ec.p, 2018525, Gd058f7ec.H, Gd058f7ec.b, d2, X2, V2, 1251318385824454, ok2, allN_ex cut2 i (by omega) h2⟩
  rcases Nat.lt_or_ge i 4 with h3 | h3
  · exact ⟨G6f4435cc.p, 2030317, G6f4435cc.H, G6f4435cc.b, d3, X3, V3, 1251161885900188, ok3, allN_ex cut3 i (by omega) h3⟩
  rcases Nat.lt_or_ge i 5 with h4 | h4
  · exact ⟨G9bbfaa21.p, 2030324, G9bbfaa21.H, G9bbfaa21.b, d4, X4, V4, 1249566472575004, ok4, allN_ex cut4 i (by omega) h4⟩
  rcases Nat.lt_or_ge i 6 with h5 | h5
  · exact ⟨G6eb744f7.p, 2018521, G6eb744f7.H, G6eb744f7.b, d5, X5, V5, 1252083365929770, ok5, allN_ex cut5 i (by omega) h5⟩
  rcases Nat.lt_or_ge i 7 with h6 | h6
  · exact ⟨G8a82dfc2.p, 2007059, G8a82dfc2.H, G8a82dfc2.b, d6, X6, V6, 1252469206941788, ok6, allN_ex cut6 i (by omega) h6⟩
  rcases Nat.lt_or_ge i 8 with h7 | h7
  · exact ⟨G4f7485b1.p, 2014707, G4f7485b1.H, G4f7485b1.b, d7, X7, V7, 1250985167030462, ok7, allN_ex cut7 i (by omega) h7⟩
  rcases Nat.lt_or_ge i 9 with h8 | h8
  · exact ⟨Ga9aa76e0.p, 2002794, Ga9aa76e0.H, Ga9aa76e0.b, d8, X8, V8, 1248492760891428, ok8, allN_ex cut8 i (by omega) h8⟩
  rcases Nat.lt_or_ge i 10 with h9 | h9
  · exact ⟨G33f5a94d.p, 1993358, G33f5a94d.H, G33f5a94d.b, d9, X9, V9, 1252348172556792, ok9, allN_ex cut9 i (by omega) h9⟩
  rcases Nat.lt_or_ge i 11 with h10 | h10
  · exact ⟨Gd16e4557.p, 2016186, Gd16e4557.H, Gd16e4557.b, d10, X10, V10, 1249436723823956, ok10, allN_ex cut10 i (by omega) h10⟩
  rcases Nat.lt_or_ge i 12 with h11 | h11
  · exact ⟨G455dc952.p, 2014591, G455dc952.H, G455dc952.b, d11, X11, V11, 1249858904839842, ok11, allN_ex cut11 i (by omega) h11⟩
  rcases Nat.lt_or_ge i 13 with h12 | h12
  · exact ⟨G74ae5386.p, 2002818, G74ae5386.H, G74ae5386.b, d12, X12, V12, 1248800142504862, ok12, allN_ex cut12 i (by omega) h12⟩
  rcases Nat.lt_or_ge i 14 with h13 | h13
  · exact ⟨Gec4bf558.p, 2021097, Gec4bf558.H, Gec4bf558.b, d13, X13, V13, 1250094675404830, ok13, allN_ex cut13 i (by omega) h13⟩
  rcases Nat.lt_or_ge i 15 with h14 | h14
  · exact ⟨G19701707.p, 1998863, G19701707.H, G19701707.b, d14, X14, V14, 1252805942385392, ok14, allN_ex cut14 i (by omega) h14⟩
  rcases Nat.lt_or_ge i 16 with h15 | h15
  · exact ⟨Ge8093df3.p, 1997034, Ge8093df3.H, Ge8093df3.b, d15, X15, V15, 1251275687872570, ok15, allN_ex cut15 i (by omega) h15⟩
  rcases Nat.lt_or_ge i 17 with h16 | h16
  · exact ⟨Geca667d8.p, 2019874, Geca667d8.H, Geca667d8.b, d16, X16, V16, 1251039863310338, ok16, allN_ex cut16 i (by omega) h16⟩
  rcases Nat.lt_or_ge i 18 with h17 | h17
  · exact ⟨Gba9b4c78.p, 1994936, Gba9b4c78.H, Gba9b4c78.b, d17, X17, V17, 1249033077968056, ok17, allN_ex cut17 i (by omega) h17⟩
  rcases Nat.lt_or_ge i 19 with h18 | h18
  · exact ⟨Ge7ea3fcc.p, 2024599, Ge7ea3fcc.H, Ge7ea3fcc.b, d18, X18, V18, 1252181130158024, ok18, allN_ex cut18 i (by omega) h18⟩
  rcases Nat.lt_or_ge i 20 with h19 | h19
  · exact ⟨G488f45a3.p, 2038004, G488f45a3.H, G488f45a3.b, d19, X19, V19, 1254031833602306, ok19, allN_ex cut19 i (by omega) h19⟩
  rcases Nat.lt_or_ge i 21 with h20 | h20
  · exact ⟨G2a6907e4.p, 2029128, G2a6907e4.H, G2a6907e4.b, d20, X20, V20, 1251308875068066, ok20, allN_ex cut20 i (by omega) h20⟩
  rcases Nat.lt_or_ge i 22 with h21 | h21
  · exact ⟨G9ca9d22a.p, 2004293, G9ca9d22a.H, G9ca9d22a.b, d21, X21, V21, 1249322291372662, ok21, allN_ex cut21 i (by omega) h21⟩
  rcases Nat.lt_or_ge i 23 with h22 | h22
  · exact ⟨G1f8547ff.p, 1992169, G1f8547ff.H, G1f8547ff.b, d22, X22, V22, 1248638534724262, ok22, allN_ex cut22 i (by omega) h22⟩
  rcases Nat.lt_or_ge i 24 with h23 | h23
  · exact ⟨Gb89cd1b0.p, 2031612, Gb89cd1b0.H, Gb89cd1b0.b, d23, X23, V23, 1254413936177104, ok23, allN_ex cut23 i (by omega) h23⟩
  rcases Nat.lt_or_ge i 25 with h24 | h24
  · exact ⟨G18a8631f.p, 2011327, G18a8631f.H, G18a8631f.b, d24, X24, V24, 1247689415183732, ok24, allN_ex cut24 i (by omega) h24⟩
  rcases Nat.lt_or_ge i 26 with h25 | h25
  · exact ⟨Gdcf4c9e0.p, 1996261, Gdcf4c9e0.H, Gdcf4c9e0.b, d25, X25, V25, 1249260466617894, ok25, allN_ex cut25 i (by omega) h25⟩
  rcases Nat.lt_or_ge i 27 with h26 | h26
  · exact ⟨G810ae7d1.p, 1984792, G810ae7d1.H, G810ae7d1.b, d26, X26, V26, 1247792245524842, ok26, allN_ex cut26 i (by omega) h26⟩
  rcases Nat.lt_or_ge i 28 with h27 | h27
  · exact ⟨Ge3e1216e.p, 1984398, Ge3e1216e.H, Ge3e1216e.b, d27, X27, V27, 1250603338381568, ok27, allN_ex cut27 i (by omega) h27⟩
  rcases Nat.lt_or_ge i 29 with h28 | h28
  · exact ⟨Gdacf67f6.p, 2013890, Gdacf67f6.H, Gdacf67f6.b, d28, X28, V28, 1256855741211850, ok28, allN_ex cut28 i (by omega) h28⟩
  rcases Nat.lt_or_ge i 30 with h29 | h29
  · exact ⟨G9e9ff777.p, 2003030, G9e9ff777.H, G9e9ff777.b, d29, X29, V29, 1249114086449470, ok29, allN_ex cut29 i (by omega) h29⟩
  rcases Nat.lt_or_ge i 31 with h30 | h30
  · exact ⟨G9ae2aead.p, 2013246, G9ae2aead.H, G9ae2aead.b, d30, X30, V30, 1257612182738642, ok30, allN_ex cut30 i (by omega) h30⟩
  rcases Nat.lt_or_ge i 32 with h31 | h31
  · exact ⟨Gfa7eebc5.p, 1964539, Gfa7eebc5.H, Gfa7eebc5.b, d31, X31, V31, 1250734834115070, ok31, allN_ex cut31 i (by omega) h31⟩
  rcases Nat.lt_or_ge i 33 with h32 | h32
  · exact ⟨G9b179ff1.p, 2049877, G9b179ff1.H, G9b179ff1.b, d32, X32, V32, 1257133736727648, ok32, allN_ex cut32 i (by omega) h32⟩
  rcases Nat.lt_or_ge i 34 with h33 | h33
  · exact ⟨Ge532f913.p, 1985311, Ge532f913.H, Ge532f913.b, d33, X33, V33, 1248982600131738, ok33, allN_ex cut33 i (by omega) h33⟩
  rcases Nat.lt_or_ge i 35 with h34 | h34
  · exact ⟨G24b89e1d.p, 1988574, G24b89e1d.H, G24b89e1d.b, d34, X34, V34, 1250007169240854, ok34, allN_ex cut34 i (by omega) h34⟩
  rcases Nat.lt_or_ge i 36 with h35 | h35
  · exact ⟨G9ecb7fc5.p, 1993935, G9ecb7fc5.H, G9ecb7fc5.b, d35, X35, V35, 1247585283371794, ok35, allN_ex cut35 i (by omega) h35⟩
  rcases Nat.lt_or_ge i 37 with h36 | h36
  · exact ⟨G33abc9fe.p, 1987106, G33abc9fe.H, G33abc9fe.b, d36, X36, V36, 1249039864843900, ok36, allN_ex cut36 i (by omega) h36⟩
  rcases Nat.lt_or_ge i 38 with h37 | h37
  · exact ⟨Ge0d5b365.p, 2056964, Ge0d5b365.H, Ge0d5b365.b, d37, X37, V37, 1257545192536510, ok37, allN_ex cut37 i (by omega) h37⟩
  rcases Nat.lt_or_ge i 39 with h38 | h38
  · exact ⟨G6c23a263.p, 1984182, G6c23a263.H, G6c23a263.b, d38, X38, V38, 1250824220610296, ok38, allN_ex cut38 i (by omega) h38⟩
  rcases Nat.lt_or_ge i 40 with h39 | h39
  · exact ⟨G9e57ff66.p, 1975681, G9e57ff66.H, G9e57ff66.b, d39, X39, V39, 1249289336858580, ok39, allN_ex cut39 i (by omega) h39⟩
  rcases Nat.lt_or_ge i 41 with h40 | h40
  · exact ⟨G6836ed01.p, 2057038, G6836ed01.H, G6836ed01.b, d40, X40, V40, 1258427806833116, ok40, allN_ex cut40 i (by omega) h40⟩
  rcases Nat.lt_or_ge i 42 with h41 | h41
  · exact ⟨Gf7589747.p, 1991552, Gf7589747.H, Gf7589747.b, d41, X41, V41, 1251996397781776, ok41, allN_ex cut41 i (by omega) h41⟩
  rcases Nat.lt_or_ge i 43 with h42 | h42
  · exact ⟨G0f56155e.p, 1984530, G0f56155e.H, G0f56155e.b, d42, X42, V42, 1249104930896546, ok42, allN_ex cut42 i (by omega) h42⟩
  rcases Nat.lt_or_ge i 44 with h43 | h43
  · exact ⟨G4a9762b0.p, 1982448, G4a9762b0.H, G4a9762b0.b, d43, X43, V43, 1249066461092446, ok43, allN_ex cut43 i (by omega) h43⟩
  rcases Nat.lt_or_ge i 45 with h44 | h44
  · exact ⟨G5d608643.p, 2044059, G5d608643.H, G5d608643.b, d44, X44, V44, 1254965003949576, ok44, allN_ex cut44 i (by omega) h44⟩
  rcases Nat.lt_or_ge i 46 with h45 | h45
  · exact ⟨G1cf8f76c.p, 1965346, G1cf8f76c.H, G1cf8f76c.b, d45, X45, V45, 1256756953152242, ok45, allN_ex cut45 i (by omega) h45⟩
  rcases Nat.lt_or_ge i 47 with h46 | h46
  · exact ⟨Gc681f512.p, 1986427, Gc681f512.H, Gc681f512.b, d46, X46, V46, 1251011733613400, ok46, allN_ex cut46 i (by omega) h46⟩
  rcases Nat.lt_or_ge i 48 with h47 | h47
  · exact ⟨Gd5984199.p, 2002833, Gd5984199.H, Gd5984199.b, d47, X47, V47, 1250063893839092, ok47, allN_ex cut47 i (by omega) h47⟩
  rcases Nat.lt_or_ge i 49 with h48 | h48
  · exact ⟨Gf55d959f.p, 2045378, Gf55d959f.H, Gf55d959f.b, d48, X48, V48, 1258485015403528, ok48, allN_ex cut48 i (by omega) h48⟩
  rcases Nat.lt_or_ge i 50 with h49 | h49
  · exact ⟨G59de33b9.p, 2058595, G59de33b9.H, G59de33b9.b, d49, X49, V49, 1260222842442994, ok49, allN_ex cut49 i (by omega) h49⟩
  rcases Nat.lt_or_ge i 51 with h50 | h50
  · exact ⟨Gb52c3b41.p, 2042672, Gb52c3b41.H, Gb52c3b41.b, d50, X50, V50, 1256385947364768, ok50, allN_ex cut50 i (by omega) h50⟩
  rcases Nat.lt_or_ge i 52 with h51 | h51
  · exact ⟨G78ef1a2f.p, 2034379, G78ef1a2f.H, G78ef1a2f.b, d51, X51, V51, 1253837119336798, ok51, allN_ex cut51 i (by omega) h51⟩
  rcases Nat.lt_or_ge i 53 with h52 | h52
  · exact ⟨G03ea46dc.p, 1987737, G03ea46dc.H, G03ea46dc.b, d52, X52, V52, 1251559913128024, ok52, allN_ex cut52 i (by omega) h52⟩
  rcases Nat.lt_or_ge i 54 with h53 | h53
  · exact ⟨G597971f5.p, 2036846, G597971f5.H, G597971f5.b, d53, X53, V53, 1258742774361012, ok53, allN_ex cut53 i (by omega) h53⟩
  rcases Nat.lt_or_ge i 55 with h54 | h54
  · exact ⟨Gef31b0a7.p, 2001387, Gef31b0a7.H, Gef31b0a7.b, d54, X54, V54, 1252680058792900, ok54, allN_ex cut54 i (by omega) h54⟩
  rcases Nat.lt_or_ge i 56 with h55 | h55
  · exact ⟨G1fd25925.p, 2031885, G1fd25925.H, G1fd25925.b, d55, X55, V55, 1253326055044108, ok55, allN_ex cut55 i (by omega) h55⟩
  rcases Nat.lt_or_ge i 57 with h56 | h56
  · exact ⟨Gb9dc4edf.p, 1978346, Gb9dc4edf.H, Gb9dc4edf.b, d56, X56, V56, 1251996599652228, ok56, allN_ex cut56 i (by omega) h56⟩
  rcases Nat.lt_or_ge i 58 with h57 | h57
  · exact ⟨G020adc1c.p, 1971451, G020adc1c.H, G020adc1c.b, d57, X57, V57, 1250559326003256, ok57, allN_ex cut57 i (by omega) h57⟩
  rcases Nat.lt_or_ge i 59 with h58 | h58
  · exact ⟨G71c5a6da.p, 2072166, G71c5a6da.H, G71c5a6da.b, d58, X58, V58, 1261831710742788, ok58, allN_ex cut58 i (by omega) h58⟩
  rcases Nat.lt_or_ge i 60 with h59 | h59
  · exact ⟨G1cc9f3c8.p, 2053405, G1cc9f3c8.H, G1cc9f3c8.b, d59, X59, V59, 1256895218913848, ok59, allN_ex cut59 i (by omega) h59⟩
  rcases Nat.lt_or_ge i 61 with h60 | h60
  · exact ⟨Ge1ea3e27.p, 1951701, Ge1ea3e27.H, Ge1ea3e27.b, d60, X60, V60, 1248856842670944, ok60, allN_ex cut60 i (by omega) h60⟩
  rcases Nat.lt_or_ge i 62 with h61 | h61
  · exact ⟨Gee6a4e83.p, 2022891, Gee6a4e83.H, Gee6a4e83.b, d61, X61, V61, 1254103597106622, ok61, allN_ex cut61 i (by omega) h61⟩
  rcases Nat.lt_or_ge i 63 with h62 | h62
  · exact ⟨Gb815f0dc.p, 1953363, Gb815f0dc.H, Gb815f0dc.b, d62, X62, V62, 1259683825201420, ok62, allN_ex cut62 i (by omega) h62⟩
  rcases Nat.lt_or_ge i 64 with h63 | h63
  · exact ⟨Gf91a4781.p, 2014421, Gf91a4781.H, Gf91a4781.b, d63, X63, V63, 1253865375750368, ok63, allN_ex cut63 i (by omega) h63⟩
  rcases Nat.lt_or_ge i 65 with h64 | h64
  · exact ⟨G0ce858c2.p, 1943341, G0ce858c2.H, G0ce858c2.b, d64, X64, V64, 1259083751562892, ok64, allN_ex cut64 i (by omega) h64⟩
  rcases Nat.lt_or_ge i 66 with h65 | h65
  · exact ⟨Gf3f84281.p, 1945809, Gf3f84281.H, Gf3f84281.b, d65, X65, V65, 1250006496285592, ok65, allN_ex cut65 i (by omega) h65⟩
  rcases Nat.lt_or_ge i 67 with h66 | h66
  · exact ⟨G0c460e7d.p, 2067373, G0c460e7d.H, G0c460e7d.b, d66, X66, V66, 1261724609239314, ok66, allN_ex cut66 i (by omega) h66⟩
  rcases Nat.lt_or_ge i 68 with h67 | h67
  · exact ⟨Geda25d14.p, 1947533, Geda25d14.H, Geda25d14.b, d67, X67, V67, 1249679548738204, ok67, allN_ex cut67 i (by omega) h67⟩
  rcases Nat.lt_or_ge i 69 with h68 | h68
  · exact ⟨G5ae9d973.p, 2045617, G5ae9d973.H, G5ae9d973.b, d68, X68, V68, 1258077486257700, ok68, allN_ex cut68 i (by omega) h68⟩
  rcases Nat.lt_or_ge i 70 with h69 | h69
  · exact ⟨Ga325f16f.p, 1991044, Ga325f16f.H, Ga325f16f.b, d69, X69, V69, 1252226810605102, ok69, allN_ex cut69 i (by omega) h69⟩
  rcases Nat.lt_or_ge i 71 with h70 | h70
  · exact ⟨G97c9ca74.p, 1903408, G97c9ca74.H, G97c9ca74.b, d70, X70, V70, 1249836326447376, ok70, allN_ex cut70 i (by omega) h70⟩
  rcases Nat.lt_or_ge i 72 with h71 | h71
  · exact ⟨G4bebf5a5.p, 1891613, G4bebf5a5.H, G4bebf5a5.b, d71, X71, V71, 1250437570192226, ok71, allN_ex cut71 i (by omega) h71⟩
  rcases Nat.lt_or_ge i 73 with h72 | h72
  · exact ⟨G3803801f.p, 1943843, G3803801f.H, G3803801f.b, d72, X72, V72, 1248497601474714, ok72, allN_ex cut72 i (by omega) h72⟩
  rcases Nat.lt_or_ge i 74 with h73 | h73
  · exact ⟨G1d01ca80.p, 1983189, G1d01ca80.H, G1d01ca80.b, d73, X73, V73, 1252315959880114, ok73, allN_ex cut73 i (by omega) h73⟩
  rcases Nat.lt_or_ge i 75 with h74 | h74
  · exact ⟨G1f84f064.p, 2053073, G1f84f064.H, G1f84f064.b, d74, X74, V74, 1258202537905246, ok74, allN_ex cut74 i (by omega) h74⟩
  rcases Nat.lt_or_ge i 76 with h75 | h75
  · exact ⟨G1a8470d4.p, 1960132, G1a8470d4.H, G1a8470d4.b, d75, X75, V75, 1251729388034688, ok75, allN_ex cut75 i (by omega) h75⟩
  rcases Nat.lt_or_ge i 77 with h76 | h76
  · exact ⟨G1a8d6e15.p, 2004105, G1a8d6e15.H, G1a8d6e15.b, d76, X76, V76, 1255654994229492, ok76, allN_ex cut76 i (by omega) h76⟩
  rcases Nat.lt_or_ge i 78 with h77 | h77
  · exact ⟨G72868ccb.p, 1937111, G72868ccb.H, G72868ccb.b, d77, X77, V77, 1252178528910088, ok77, allN_ex cut77 i (by omega) h77⟩
  rcases Nat.lt_or_ge i 79 with h78 | h78
  · exact ⟨G035d05eb.p, 1951506, G035d05eb.H, G035d05eb.b, d78, X78, V78, 1250712207907116, ok78, allN_ex cut78 i (by omega) h78⟩
  rcases Nat.lt_or_ge i 80 with h79 | h79
  · exact ⟨Gdfba1945.p, 1987069, Gdfba1945.H, Gdfba1945.b, d79, X79, V79, 1250863492834644, ok79, allN_ex cut79 i (by omega) h79⟩
  rcases Nat.lt_or_ge i 81 with h80 | h80
  · exact ⟨G41d79471.p, 1969216, G41d79471.H, G41d79471.b, d80, X80, V80, 1252947081230638, ok80, allN_ex cut80 i (by omega) h80⟩
  rcases Nat.lt_or_ge i 82 with h81 | h81
  · exact ⟨G6aae66cf.p, 2011527, G6aae66cf.H, G6aae66cf.b, d81, X81, V81, 1248980472709196, ok81, allN_ex cut81 i (by omega) h81⟩
  rcases Nat.lt_or_ge i 83 with h82 | h82
  · exact ⟨Gb6b045ab.p, 1969811, Gb6b045ab.H, Gb6b045ab.b, d82, X82, V82, 1256851676724724, ok82, allN_ex cut82 i (by omega) h82⟩
  rcases Nat.lt_or_ge i 84 with h83 | h83
  · exact ⟨G256e1321.p, 1965701, G256e1321.H, G256e1321.b, d83, X83, V83, 1251967218370186, ok83, allN_ex cut83 i (by omega) h83⟩
  rcases Nat.lt_or_ge i 85 with h84 | h84
  · exact ⟨G969a56d3.p, 2012114, G969a56d3.H, G969a56d3.b, d84, X84, V84, 1250168047732838, ok84, allN_ex cut84 i (by omega) h84⟩
  rcases Nat.lt_or_ge i 86 with h85 | h85
  · exact ⟨G4d6cdc97.p, 1970552, G4d6cdc97.H, G4d6cdc97.b, d85, X85, V85, 1256657947920434, ok85, allN_ex cut85 i (by omega) h85⟩
  rcases Nat.lt_or_ge i 87 with h86 | h86
  · exact ⟨G8079e2bb.p, 1925161, G8079e2bb.H, G8079e2bb.b, d86, X86, V86, 1251306958676064, ok86, allN_ex cut86 i (by omega) h86⟩
  rcases Nat.lt_or_ge i 88 with h87 | h87
  · exact ⟨G3b5e9478.p, 1943276, G3b5e9478.H, G3b5e9478.b, d87, X87, V87, 1252394656499080, ok87, allN_ex cut87 i (by omega) h87⟩
  rcases Nat.lt_or_ge i 89 with h88 | h88
  · exact ⟨Gadd7b156.p, 2048234, Gadd7b156.H, Gadd7b156.b, d88, X88, V88, 1258812150994002, ok88, allN_ex cut88 i (by omega) h88⟩
  rcases Nat.lt_or_ge i 90 with h89 | h89
  · exact ⟨Gbca8ad61.p, 1989985, Gbca8ad61.H, Gbca8ad61.b, d89, X89, V89, 1249724035053854, ok89, allN_ex cut89 i (by omega) h89⟩
  rcases Nat.lt_or_ge i 91 with h90 | h90
  · exact ⟨G0e43f712.p, 2028072, G0e43f712.H, G0e43f712.b, d90, X90, V90, 1251747028125268, ok90, allN_ex cut90 i (by omega) h90⟩
  rcases Nat.lt_or_ge i 92 with h91 | h91
  · exact ⟨G63583307.p, 2047939, G63583307.H, G63583307.b, d91, X91, V91, 1259386682277258, ok91, allN_ex cut91 i (by omega) h91⟩
  rcases Nat.lt_or_ge i 93 with h92 | h92
  · exact ⟨G7bcd2f49.p, 1987124, G7bcd2f49.H, G7bcd2f49.b, d92, X92, V92, 1250796411867964, ok92, allN_ex cut92 i (by omega) h92⟩
  rcases Nat.lt_or_ge i 94 with h93 | h93
  · exact ⟨Ga2ce0557.p, 1988963, Ga2ce0557.H, Ga2ce0557.b, d93, X93, V93, 1260359718306454, ok93, allN_ex cut93 i (by omega) h93⟩
  rcases Nat.lt_or_ge i 95 with h94 | h94
  · exact ⟨G995ade78.p, 1984788, G995ade78.H, G995ade78.b, d94, X94, V94, 1250790568482220, ok94, allN_ex cut94 i (by omega) h94⟩
  rcases Nat.lt_or_ge i 96 with h95 | h95
  · exact ⟨G65fb5cb1.p, 2000756, G65fb5cb1.H, G65fb5cb1.b, d95, X95, V95, 1260274163738264, ok95, allN_ex cut95 i (by omega) h95⟩
  rcases Nat.lt_or_ge i 97 with h96 | h96
  · exact ⟨Gad929dfa.p, 1932405, Gad929dfa.H, Gad929dfa.b, d96, X96, V96, 1251690348379922, ok96, allN_ex cut96 i (by omega) h96⟩
  rcases Nat.lt_or_ge i 98 with h97 | h97
  · exact ⟨Ge5e30603.p, 2054776, Ge5e30603.H, Ge5e30603.b, d97, X97, V97, 1263225310668016, ok97, allN_ex cut97 i (by omega) h97⟩
  rcases Nat.lt_or_ge i 99 with h98 | h98
  · exact ⟨Gccd1133f.p, 1940559, Gccd1133f.H, Gccd1133f.b, d98, X98, V98, 1249706148135308, ok98, allN_ex cut98 i (by omega) h98⟩
  rcases Nat.lt_or_ge i 100 with h99 | h99
  · exact ⟨G39cd57f7.p, 1946342, G39cd57f7.H, G39cd57f7.b, d99, X99, V99, 1249517005052774, ok99, allN_ex cut99 i (by omega) h99⟩
  rcases Nat.lt_or_ge i 101 with h100 | h100
  · exact ⟨Ge07d452b.p, 1989658, Ge07d452b.H, Ge07d452b.b, d100, X100, V100, 1249148640917418, ok100, allN_ex cut100 i (by omega) h100⟩
  rcases Nat.lt_or_ge i 102 with h101 | h101
  · exact ⟨G83ebd5a9.p, 1993490, G83ebd5a9.H, G83ebd5a9.b, d101, X101, V101, 1251489224654084, ok101, allN_ex cut101 i (by omega) h101⟩
  rcases Nat.lt_or_ge i 103 with h102 | h102
  · exact ⟨Ge72c0d56.p, 2072896, Ge72c0d56.H, Ge72c0d56.b, d102, X102, V102, 1265356367783308, ok102, allN_ex cut102 i (by omega) h102⟩
  rcases Nat.lt_or_ge i 104 with h103 | h103
  · exact ⟨G7a71a614.p, 1948688, G7a71a614.H, G7a71a614.b, d103, X103, V103, 1253978952657504, ok103, allN_ex cut103 i (by omega) h103⟩
  rcases Nat.lt_or_ge i 105 with h104 | h104
  · exact ⟨G62c9804f.p, 2019104, G62c9804f.H, G62c9804f.b, d104, X104, V104, 1251183275510766, ok104, allN_ex cut104 i (by omega) h104⟩
  rcases Nat.lt_or_ge i 106 with h105 | h105
  · exact ⟨G75f8d2c0.p, 2026409, G75f8d2c0.H, G75f8d2c0.b, d105, X105, V105, 1260926518709182, ok105, allN_ex cut105 i (by omega) h105⟩
  rcases Nat.lt_or_ge i 107 with h106 | h106
  · exact ⟨Gb7dea7dd.p, 2085571, Gb7dea7dd.H, Gb7dea7dd.b, d106, X106, V106, 1267026907740114, ok106, allN_ex cut106 i (by omega) h106⟩
  rcases Nat.lt_or_ge i 108 with h107 | h107
  · exact ⟨Gba0e3be3.p, 1974817, Gba0e3be3.H, Gba0e3be3.b, d107, X107, V107, 1250554820959972, ok107, allN_ex cut107 i (by omega) h107⟩
  rcases Nat.lt_or_ge i 109 with h108 | h108
  · exact ⟨G5867aa89.p, 1962871, G5867aa89.H, G5867aa89.b, d108, X108, V108, 1255208501837986, ok108, allN_ex cut108 i (by omega) h108⟩
  rcases Nat.lt_or_ge i 110 with h109 | h109
  · exact ⟨Gc9a6081e.p, 2001866, Gc9a6081e.H, Gc9a6081e.b, d109, X109, V109, 1251546530423066, ok109, allN_ex cut109 i (by omega) h109⟩
  rcases Nat.lt_or_ge i 111 with h110 | h110
  · exact ⟨G819c98f3.p, 1988524, G819c98f3.H, G819c98f3.b, d110, X110, V110, 1250339736098708, ok110, allN_ex cut110 i (by omega) h110⟩
  rcases Nat.lt_or_ge i 112 with h111 | h111
  · exact ⟨G3c600ddc.p, 2004370, G3c600ddc.H, G3c600ddc.b, d111, X111, V111, 1251460823705326, ok111, allN_ex cut111 i (by omega) h111⟩
  rcases Nat.lt_or_ge i 113 with h112 | h112
  · exact ⟨G699fabc5.p, 1964192, G699fabc5.H, G699fabc5.b, d112, X112, V112, 1255540120308288, ok112, allN_ex cut112 i (by omega) h112⟩
  rcases Nat.lt_or_ge i 114 with h113 | h113
  · exact ⟨G4c963f55.p, 1993600, G4c963f55.H, G4c963f55.b, d113, X113, V113, 1252153201076382, ok113, allN_ex cut113 i (by omega) h113⟩
  rcases Nat.lt_or_ge i 115 with h114 | h114
  · exact ⟨G98541075.p, 2001512, G98541075.H, G98541075.b, d114, X114, V114, 1250358756375186, ok114, allN_ex cut114 i (by omega) h114⟩
  rcases Nat.lt_or_ge i 116 with h115 | h115
  · exact ⟨Gdbef9c8d.p, 1997649, Gdbef9c8d.H, Gdbef9c8d.b, d115, X115, V115, 1251124770270602, ok115, allN_ex cut115 i (by omega) h115⟩
  rcases Nat.lt_or_ge i 117 with h116 | h116
  · exact ⟨Gebd85aca.p, 1989149, Gebd85aca.H, Gebd85aca.b, d116, X116, V116, 1251356956895776, ok116, allN_ex cut116 i (by omega) h116⟩
  rcases Nat.lt_or_ge i 118 with h117 | h117
  · exact ⟨Gbd125d59.p, 2020079, Gbd125d59.H, Gbd125d59.b, d117, X117, V117, 1253662657458214, ok117, allN_ex cut117 i (by omega) h117⟩
  rcases Nat.lt_or_ge i 119 with h118 | h118
  · exact ⟨Gf254735f.p, 2045039, Gf254735f.H, Gf254735f.b, d118, X118, V118, 1262707065707482, ok118, allN_ex cut118 i (by omega) h118⟩
  rcases Nat.lt_or_ge i 120 with h119 | h119
  · exact ⟨G818d27df.p, 2021137, G818d27df.H, G818d27df.b, d119, X119, V119, 1251880859717386, ok119, allN_ex cut119 i (by omega) h119⟩
  rcases Nat.lt_or_ge i 121 with h120 | h120
  · exact ⟨Gb5109337.p, 1991511, Gb5109337.H, Gb5109337.b, d120, X120, V120, 1250761430245120, ok120, allN_ex cut120 i (by omega) h120⟩
  rcases Nat.lt_or_ge i 122 with h121 | h121
  · exact ⟨G365f1e5c.p, 1918022, G365f1e5c.H, G365f1e5c.b, d121, X121, V121, 1255120484633354, ok121, allN_ex cut121 i (by omega) h121⟩
  rcases Nat.lt_or_ge i 123 with h122 | h122
  · exact ⟨Gffbb01c8.p, 2055303, Gffbb01c8.H, Gffbb01c8.b, d122, X122, V122, 1263729843701496, ok122, allN_ex cut122 i (by omega) h122⟩
  rcases Nat.lt_or_ge i 124 with h123 | h123
  · exact ⟨Gad3af48d.p, 2004815, Gad3af48d.H, Gad3af48d.b, d123, X123, V123, 1260187168653892, ok123, allN_ex cut123 i (by omega) h123⟩
  rcases Nat.lt_or_ge i 125 with h124 | h124
  · exact ⟨G4fb687b9.p, 2009419, G4fb687b9.H, G4fb687b9.b, d124, X124, V124, 1251656983635180, ok124, allN_ex cut124 i (by omega) h124⟩
  rcases Nat.lt_or_ge i 126 with h125 | h125
  · exact ⟨G934e4688.p, 2021739, G934e4688.H, G934e4688.b, d125, X125, V125, 1254541042872512, ok125, allN_ex cut125 i (by omega) h125⟩
  rcases Nat.lt_or_ge i 127 with h126 | h126
  · exact ⟨G638c244b.p, 2052172, G638c244b.H, G638c244b.b, d126, X126, V126, 1263566346515546, ok126, allN_ex cut126 i (by omega) h126⟩
  rcases Nat.lt_or_ge i 128 with h127 | h127
  · exact ⟨G70359ff8.p, 1976028, G70359ff8.H, G70359ff8.b, d127, X127, V127, 1252902896552912, ok127, allN_ex cut127 i (by omega) h127⟩
  rcases Nat.lt_or_ge i 129 with h128 | h128
  · exact ⟨G4bc795e7.p, 2013463, G4bc795e7.H, G4bc795e7.b, d128, X128, V128, 1250754644579016, ok128, allN_ex cut128 i (by omega) h128⟩
  rcases Nat.lt_or_ge i 130 with h129 | h129
  · exact ⟨G5480eafe.p, 1967613, G5480eafe.H, G5480eafe.b, d129, X129, V129, 1250788853000718, ok129, allN_ex cut129 i (by omega) h129⟩
  rcases Nat.lt_or_ge i 131 with h130 | h130
  · exact ⟨G79b6824f.p, 2036870, G79b6824f.H, G79b6824f.b, d130, X130, V130, 1260700583012188, ok130, allN_ex cut130 i (by omega) h130⟩
  rcases Nat.lt_or_ge i 132 with h131 | h131
  · exact ⟨G67adacad.p, 1976969, G67adacad.H, G67adacad.b, d131, X131, V131, 1250593703010830, ok131, allN_ex cut131 i (by omega) h131⟩
  rcases Nat.lt_or_ge i 133 with h132 | h132
  · exact ⟨Ge95fcc99.p, 2021307, Ge95fcc99.H, Ge95fcc99.b, d132, X132, V132, 1261029325053312, ok132, allN_ex cut132 i (by omega) h132⟩
  rcases Nat.lt_or_ge i 134 with h133 | h133
  · exact ⟨G57d8a794.p, 2054609, G57d8a794.H, G57d8a794.b, d133, X133, V133, 1266641506311086, ok133, allN_ex cut133 i (by omega) h133⟩
  rcases Nat.lt_or_ge i 135 with h134 | h134
  · exact ⟨G2907439a.p, 2019644, G2907439a.H, G2907439a.b, d134, X134, V134, 1253938103066190, ok134, allN_ex cut134 i (by omega) h134⟩
  rcases Nat.lt_or_ge i 136 with h135 | h135
  · exact ⟨G54140c7b.p, 1926626, G54140c7b.H, G54140c7b.b, d135, X135, V135, 1255874216007540, ok135, allN_ex cut135 i (by omega) h135⟩
  rcases Nat.lt_or_ge i 137 with h136 | h136
  · exact ⟨G10cd2db5.p, 2051358, G10cd2db5.H, G10cd2db5.b, d136, X136, V136, 1266565400300714, ok136, allN_ex cut136 i (by omega) h136⟩
  rcases Nat.lt_or_ge i 138 with h137 | h137
  · exact ⟨Gba969295.p, 2025074, Gba969295.H, Gba969295.b, d137, X137, V137, 1260827424516978, ok137, allN_ex cut137 i (by omega) h137⟩
  rcases Nat.lt_or_ge i 139 with h138 | h138
  · exact ⟨Gdfa0176a.p, 2028680, Gdfa0176a.H, Gdfa0176a.b, d138, X138, V138, 1257507924965148, ok138, allN_ex cut138 i (by omega) h138⟩
  rcases Nat.lt_or_ge i 140 with h139 | h139
  · exact ⟨G12a9a907.p, 1984359, G12a9a907.H, G12a9a907.b, d139, X139, V139, 1256587151553828, ok139, allN_ex cut139 i (by omega) h139⟩
  rcases Nat.lt_or_ge i 141 with h140 | h140
  · exact ⟨G494e6a92.p, 1971819, G494e6a92.H, G494e6a92.b, d140, X140, V140, 1256385105512666, ok140, allN_ex cut140 i (by omega) h140⟩
  rcases Nat.lt_or_ge i 142 with h141 | h141
  · exact ⟨G9a83b0ab.p, 2033046, G9a83b0ab.H, G9a83b0ab.b, d141, X141, V141, 1259157296416512, ok141, allN_ex cut141 i (by omega) h141⟩
  rcases Nat.lt_or_ge i 143 with h142 | h142
  · exact ⟨Ge0c0126f.p, 1940324, Ge0c0126f.H, Ge0c0126f.b, d142, X142, V142, 1249627624819094, ok142, allN_ex cut142 i (by omega) h142⟩
  rcases Nat.lt_or_ge i 144 with h143 | h143
  · exact ⟨G03f40f24.p, 1960281, G03f40f24.H, G03f40f24.b, d143, X143, V143, 1252270191726858, ok143, allN_ex cut143 i (by omega) h143⟩
  rcases Nat.lt_or_ge i 145 with h144 | h144
  · exact ⟨Gca3ceec0.p, 1960628, Gca3ceec0.H, Gca3ceec0.b, d144, X144, V144, 1252756819524192, ok144, allN_ex cut144 i (by omega) h144⟩
  rcases Nat.lt_or_ge i 146 with h145 | h145
  · exact ⟨Gf25ef3e5.p, 1964337, Gf25ef3e5.H, Gf25ef3e5.b, d145, X145, V145, 1252190442479882, ok145, allN_ex cut145 i (by omega) h145⟩
  rcases Nat.lt_or_ge i 147 with h146 | h146
  · exact ⟨Ge73ed310.p, 2083468, Ge73ed310.H, Ge73ed310.b, d146, X146, V146, 1266027366291418, ok146, allN_ex cut146 i (by omega) h146⟩
  rcases Nat.lt_or_ge i 148 with h147 | h147
  · exact ⟨G017e4ee8.p, 1987401, G017e4ee8.H, G017e4ee8.b, d147, X147, V147, 1249572090716862, ok147, allN_ex cut147 i (by omega) h147⟩
  rcases Nat.lt_or_ge i 149 with h148 | h148
  · exact ⟨Gf6152d3b.p, 1975747, Gf6152d3b.H, Gf6152d3b.b, d148, X148, V148, 1249452333653254, ok148, allN_ex cut148 i (by omega) h148⟩
  rcases Nat.lt_or_ge i 150 with h149 | h149
  · exact ⟨G0b8ec7bd.p, 2031319, G0b8ec7bd.H, G0b8ec7bd.b, d149, X149, V149, 1260606746251772, ok149, allN_ex cut149 i (by omega) h149⟩
  rcases Nat.lt_or_ge i 151 with h150 | h150
  · exact ⟨G249d1a19.p, 2025388, G249d1a19.H, G249d1a19.b, d150, X150, V150, 1257443112403488, ok150, allN_ex cut150 i (by omega) h150⟩
  rcases Nat.lt_or_ge i 152 with h151 | h151
  · exact ⟨G75fcd5c1.p, 1971320, G75fcd5c1.H, G75fcd5c1.b, d151, X151, V151, 1249771514904174, ok151, allN_ex cut151 i (by omega) h151⟩
  rcases Nat.lt_or_ge i 153 with h152 | h152
  · exact ⟨G111c642e.p, 2006097, G111c642e.H, G111c642e.b, d152, X152, V152, 1256424376715826, ok152, allN_ex cut152 i (by omega) h152⟩
  rcases Nat.lt_or_ge i 154 with h153 | h153
  · exact ⟨Gaebc7e4b.p, 1995925, Gaebc7e4b.H, Gaebc7e4b.b, d153, X153, V153, 1252958955389914, ok153, allN_ex cut153 i (by omega) h153⟩
  rcases Nat.lt_or_ge i 155 with h154 | h154
  · exact ⟨G7b8bdc20.p, 2022452, G7b8bdc20.H, G7b8bdc20.b, d154, X154, V154, 1252328668156814, ok154, allN_ex cut154 i (by omega) h154⟩
  rcases Nat.lt_or_ge i 156 with h155 | h155
  · exact ⟨Gf4914619.p, 1997330, Gf4914619.H, Gf4914619.b, d155, X155, V155, 1253138134101276, ok155, allN_ex cut155 i (by omega) h155⟩
  rcases Nat.lt_or_ge i 157 with h156 | h156
  · exact ⟨G5f3c8b64.p, 2094698, G5f3c8b64.H, G5f3c8b64.b, d156, X156, V156, 1269439890105516, ok156, allN_ex cut156 i (by omega) h156⟩
  rcases Nat.lt_or_ge i 158 with h157 | h157
  · exact ⟨G944d157b.p, 2035529, G944d157b.H, G944d157b.b, d157, X157, V157, 1261010302697974, ok157, allN_ex cut157 i (by omega) h157⟩
  rcases Nat.lt_or_ge i 159 with h158 | h158
  · exact ⟨G6eebf4ac.p, 1925683, G6eebf4ac.H, G6eebf4ac.b, d158, X158, V158, 1249110099069164, ok158, allN_ex cut158 i (by omega) h158⟩
  rcases Nat.lt_or_ge i 160 with h159 | h159
  · exact ⟨Ge21aa935.p, 2018544, Ge21aa935.H, Ge21aa935.b, d159, X159, V159, 1249182076116530, ok159, allN_ex cut159 i (by omega) h159⟩
  rcases Nat.lt_or_ge i 161 with h160 | h160
  · exact ⟨Ge6aee57a.p, 2034250, Ge6aee57a.H, Ge6aee57a.b, d160, X160, V160, 1250388050262732, ok160, allN_ex cut160 i (by omega) h160⟩
  rcases Nat.lt_or_ge i 162 with h161 | h161
  · exact ⟨G84f6b30a.p, 2034272, G84f6b30a.H, G84f6b30a.b, d161, X161, V161, 1250129668833230, ok161, allN_ex cut161 i (by omega) h161⟩
  rcases Nat.lt_or_ge i 163 with h162 | h162
  · exact ⟨G430e8247.p, 2038182, G430e8247.H, G430e8247.b, d162, X162, V162, 1250397479908818, ok162, allN_ex cut162 i (by omega) h162⟩
  rcases Nat.lt_or_ge i 164 with h163 | h163
  · exact ⟨G95892231.p, 1930599, G95892231.H, G95892231.b, d163, X163, V163, 1249443403210754, ok163, allN_ex cut163 i (by omega) h163⟩
  rcases Nat.lt_or_ge i 165 with h164 | h164
  · exact ⟨Gc1b8c1d3.p, 2022458, Gc1b8c1d3.H, Gc1b8c1d3.b, d164, X164, V164, 1250313904420878, ok164, allN_ex cut164 i (by omega) h164⟩
  rcases Nat.lt_or_ge i 166 with h165 | h165
  · exact ⟨G298e9ff3.p, 2041033, G298e9ff3.H, G298e9ff3.b, d165, X165, V165, 1258848585134654, ok165, allN_ex cut165 i (by omega) h165⟩
  rcases Nat.lt_or_ge i 167 with h166 | h166
  · exact ⟨G74804464.p, 1894077, G74804464.H, G74804464.b, d166, X166, V166, 1250478205902838, ok166, allN_ex cut166 i (by omega) h166⟩
  rcases Nat.lt_or_ge i 168 with h167 | h167
  · exact ⟨Ge87a7baa.p, 2026382, Ge87a7baa.H, Ge87a7baa.b, d167, X167, V167, 1251261073734038, ok167, allN_ex cut167 i (by omega) h167⟩
  rcases Nat.lt_or_ge i 169 with h168 | h168
  · exact ⟨Ga60f835b.p, 1894350, Ga60f835b.H, Ga60f835b.b, d168, X168, V168, 1250579760730884, ok168, allN_ex cut168 i (by omega) h168⟩
  rcases Nat.lt_or_ge i 170 with h169 | h169
  · exact ⟨Gf9a132b0.p, 2018528, Gf9a132b0.H, Gf9a132b0.b, d169, X169, V169, 1249573003695110, ok169, allN_ex cut169 i (by omega) h169⟩
  rcases Nat.lt_or_ge i 171 with h170 | h170
  · exact ⟨G640cfe3f.p, 2014588, G640cfe3f.H, G640cfe3f.b, d170, X170, V170, 1251375313476886, ok170, allN_ex cut170 i (by omega) h170⟩
  rcases Nat.lt_or_ge i 172 with h171 | h171
  · exact ⟨G2a5a4c70.p, 2088867, G2a5a4c70.H, G2a5a4c70.b, d171, X171, V171, 1271707986041398, ok171, allN_ex cut171 i (by omega) h171⟩
  rcases Nat.lt_or_ge i 173 with h172 | h172
  · exact ⟨G0c31039e.p, 2000670, G0c31039e.H, G0c31039e.b, d172, X172, V172, 1255622398565370, ok172, allN_ex cut172 i (by omega) h172⟩
  rcases Nat.lt_or_ge i 174 with h173 | h173
  · exact ⟨G42e23d50.p, 2065192, G42e23d50.H, G42e23d50.b, d173, X173, V173, 1261655422359734, ok173, allN_ex cut173 i (by omega) h173⟩
  rcases Nat.lt_or_ge i 175 with h174 | h174
  · exact ⟨G8071dae2.p, 2109883, G8071dae2.H, G8071dae2.b, d174, X174, V174, 1272805543745326, ok174, allN_ex cut174 i (by omega) h174⟩
  rcases Nat.lt_or_ge i 176 with h175 | h175
  · exact ⟨G3e691b32.p, 2000463, G3e691b32.H, G3e691b32.b, d175, X175, V175, 1255105184098230, ok175, allN_ex cut175 i (by omega) h175⟩
  rcases Nat.lt_or_ge i 177 with h176 | h176
  · exact ⟨G0e43fba4.p, 2026378, G0e43fba4.H, G0e43fba4.b, d176, X176, V176, 1250740091745602, ok176, allN_ex cut176 i (by omega) h176⟩
  rcases Nat.lt_or_ge i 178 with h177 | h177
  · exact ⟨G376fe09c.p, 2036190, G376fe09c.H, G376fe09c.b, d177, X177, V177, 1249615712217554, ok177, allN_ex cut177 i (by omega) h177⟩
  rcases Nat.lt_or_ge i 179 with h178 | h178
  · exact ⟨G838a1ba4.p, 2002863, G838a1ba4.H, G838a1ba4.b, d178, X178, V178, 1259644905641090, ok178, allN_ex cut178 i (by omega) h178⟩
  rcases Nat.lt_or_ge i 180 with h179 | h179
  · exact ⟨G26eb6f90.p, 2042109, G26eb6f90.H, G26eb6f90.b, d179, X179, V179, 1250779828636404, ok179, allN_ex cut179 i (by omega) h179⟩
  rcases Nat.lt_or_ge i 181 with h180 | h180
  · exact ⟨G842bf1d9.p, 2041993, G842bf1d9.H, G842bf1d9.b, d180, X180, V180, 1260860319690940, ok180, allN_ex cut180 i (by omega) h180⟩
  rcases Nat.lt_or_ge i 182 with h181 | h181
  · exact ⟨G5bf789fe.p, 2018524, G5bf789fe.H, G5bf789fe.b, d181, X181, V181, 1250791816247550, ok181, allN_ex cut181 i (by omega) h181⟩
  rcases Nat.lt_or_ge i 183 with h182 | h182
  · exact ⟨G24707598.p, 2079293, G24707598.H, G24707598.b, d182, X182, V182, 1267854096175026, ok182, allN_ex cut182 i (by omega) h182⟩
  rcases Nat.lt_or_ge i 184 with h183 | h183
  · exact ⟨Gece3003d.p, 2002794, Gece3003d.H, Gece3003d.b, d183, X183, V183, 1252811932742786, ok183, allN_ex cut183 i (by omega) h183⟩
  rcases Nat.lt_or_ge i 185 with h184 | h184
  · exact ⟨G80a70da5.p, 2034247, G80a70da5.H, G80a70da5.b, d184, X184, V184, 1250907825432996, ok184, allN_ex cut184 i (by omega) h184⟩
  rcases Nat.lt_or_ge i 186 with h185 | h185
  · exact ⟨G62b06746.p, 2034245, G62b06746.H, G62b06746.b, d185, X185, V185, 1251403007117966, ok185, allN_ex cut185 i (by omega) h185⟩
  rcases Nat.lt_or_ge i 187 with h186 | h186
  · exact ⟨Ga6a2aa58.p, 2026386, Ga6a2aa58.H, Ga6a2aa58.b, d186, X186, V186, 1249984625449304, ok186, allN_ex cut186 i (by omega) h186⟩
  rcases Nat.lt_or_ge i 188 with h187 | h187
  · exact ⟨G86efb281.p, 2010960, G86efb281.H, G86efb281.b, d187, X187, V187, 1260333161532812, ok187, allN_ex cut187 i (by omega) h187⟩
  rcases Nat.lt_or_ge i 189 with h188 | h188
  · exact ⟨G4e1dadd4.p, 2034246, G4e1dadd4.H, G4e1dadd4.b, d188, X188, V188, 1250035370621600, ok188, allN_ex cut188 i (by omega) h188⟩
  rcases Nat.lt_or_ge i 190 with h189 | h189
  · exact ⟨Gbc6556ad.p, 2032891, Gbc6556ad.H, Gbc6556ad.b, d189, X189, V189, 1251528755278154, ok189, allN_ex cut189 i (by omega) h189⟩
  rcases Nat.lt_or_ge i 191 with h190 | h190
  · exact ⟨Gff1356e4.p, 2034245, Gff1356e4.H, Gff1356e4.b, d190, X190, V190, 1250594344751006, ok190, allN_ex cut190 i (by omega) h190⟩
  rcases Nat.lt_or_ge i 192 with h191 | h191
  · exact ⟨Gfd73453a.p, 2010662, Gfd73453a.H, Gfd73453a.b, d191, X191, V191, 1251644504545186, ok191, allN_ex cut191 i (by omega) h191⟩
  rcases Nat.lt_or_ge i 193 with h192 | h192
  · exact ⟨G7aabd8c9.p, 2049972, G7aabd8c9.H, G7aabd8c9.b, d192, X192, V192, 1250051426681816, ok192, allN_ex cut192 i (by omega) h192⟩
  rcases Nat.lt_or_ge i 194 with h193 | h193
  · exact ⟨G876ed260.p, 2042107, G876ed260.H, G876ed260.b, d193, X193, V193, 1250716383611460, ok193, allN_ex cut193 i (by omega) h193⟩
  rcases Nat.lt_or_ge i 195 with h194 | h194
  · exact ⟨Ga51ba9d0.p, 2026379, Ga51ba9d0.H, Ga51ba9d0.b, d194, X194, V194, 1249908831749196, ok194, allN_ex cut194 i (by omega) h194⟩
  rcases Nat.lt_or_ge i 196 with h195 | h195
  · exact ⟨Gcd77d77c.p, 2026382, Gcd77d77c.H, Gcd77d77c.b, d195, X195, V195, 1250639549008468, ok195, allN_ex cut195 i (by omega) h195⟩
  rcases Nat.lt_or_ge i 197 with h196 | h196
  · exact ⟨Gef813881.p, 1989029, Gef813881.H, Gef813881.b, d196, X196, V196, 1257867979027488, ok196, allN_ex cut196 i (by omega) h196⟩
  rcases Nat.lt_or_ge i 198 with h197 | h197
  · exact ⟨Gc8c8cf1e.p, 2038292, Gc8c8cf1e.H, Gc8c8cf1e.b, d197, X197, V197, 1262680659469932, ok197, allN_ex cut197 i (by omega) h197⟩
  rcases Nat.lt_or_ge i 199 with h198 | h198
  · exact ⟨Gbacf469d.p, 2132248, Gbacf469d.H, Gbacf469d.b, d198, X198, V198, 1276927366013988, ok198, allN_ex cut198 i (by omega) h198⟩
  rcases Nat.lt_or_ge i 200 with h199 | h199
  · exact ⟨G0c1043b5.p, 2110680, G0c1043b5.H, G0c1043b5.b, d199, X199, V199, 1274133530241568, ok199, allN_ex cut199 i (by omega) h199⟩
  rcases Nat.lt_or_ge i 201 with h200 | h200
  · exact ⟨G554f9292.p, 2014110, G554f9292.H, G554f9292.b, d200, X200, V200, 1252315016783428, ok200, allN_ex cut200 i (by omega) h200⟩
  rcases Nat.lt_or_ge i 202 with h201 | h201
  · exact ⟨G554f9292.p, 2014110, G554f9292.H, G554f9292.b, d201, X201, V201, 1252315016783428, ok201, allN_ex cut201 i (by omega) h201⟩
  rcases Nat.lt_or_ge i 203 with h202 | h202
  · exact ⟨Gfb092c4b.p, 1978726, Gfb092c4b.H, Gfb092c4b.b, d202, X202, V202, 1251172297244278, ok202, allN_ex cut202 i (by omega) h202⟩
  rcases Nat.lt_or_ge i 204 with h203 | h203
  · exact ⟨Gfb092c4b.p, 1978726, Gfb092c4b.H, Gfb092c4b.b, d203, X203, V203, 1251172297244278, ok203, allN_ex cut203 i (by omega) h203⟩
  rcases Nat.lt_or_ge i 205 with h204 | h204
  · exact ⟨Ga8aee142.p, 2085094, Ga8aee142.H, Ga8aee142.b, d204, X204, V204, 1266737634868338, ok204, allN_ex cut204 i (by omega) h204⟩
  rcases Nat.lt_or_ge i 206 with h205 | h205
  · exact ⟨G08af32ef.p, 2042106, G08af32ef.H, G08af32ef.b, d205, X205, V205, 1250124793008598, ok205, allN_ex cut205 i (by omega) h205⟩
  rcases Nat.lt_or_ge i 207 with h206 | h206
  · exact ⟨G5cf2bac2.p, 2049969, G5cf2bac2.H, G5cf2bac2.b, d206, X206, V206, 1250531734397172, ok206, allN_ex cut206 i (by omega) h206⟩
  rcases Nat.lt_or_ge i 208 with h207 | h207
  · exact ⟨G4684bdfa.p, 2042107, G4684bdfa.H, G4684bdfa.b, d207, X207, V207, 1250363499373936, ok207, allN_ex cut207 i (by omega) h207⟩
  rcases Nat.lt_or_ge i 209 with h208 | h208
  · exact ⟨Ga99b3d74.p, 2042106, Ga99b3d74.H, Ga99b3d74.b, d208, X208, V208, 1250588566132566, ok208, allN_ex cut208 i (by omega) h208⟩
  rcases Nat.lt_or_ge i 210 with h209 | h209
  · exact ⟨G9e3339d3.p, 2042108, G9e3339d3.H, G9e3339d3.b, d209, X209, V209, 1250616541979486, ok209, allN_ex cut209 i (by omega) h209⟩
  rcases Nat.lt_or_ge i 211 with h210 | h210
  · exact ⟨Gebbd960c.p, 2049972, Gebbd960c.H, Gebbd960c.b, d210, X210, V210, 1250735178513460, ok210, allN_ex cut210 i (by omega) h210⟩
  rcases Nat.lt_or_ge i 212 with h211 | h211
  · exact ⟨G4296b168.p, 2049971, G4296b168.H, G4296b168.b, d211, X211, V211, 1250621617106690, ok211, allN_ex cut211 i (by omega) h211⟩
  rcases Nat.lt_or_ge i 213 with h212 | h212
  · exact ⟨Gf7b3e18a.p, 2049970, Gf7b3e18a.H, Gf7b3e18a.b, d212, X212, V212, 1250321428479420, ok212, allN_ex cut212 i (by omega) h212⟩
  rcases Nat.lt_or_ge i 214 with h213 | h213
  · exact ⟨G2f65c339.p, 2049971, G2f65c339.H, G2f65c339.b, d213, X213, V213, 1251229182250162, ok213, allN_ex cut213 i (by omega) h213⟩
  rcases Nat.lt_or_ge i 215 with h214 | h214
  · exact ⟨G44e2f6d3.p, 2034248, G44e2f6d3.H, G44e2f6d3.b, d214, X214, V214, 1250264112459372, ok214, allN_ex cut214 i (by omega) h214⟩
  rcases Nat.lt_or_ge i 216 with h215 | h215
  · exact ⟨G0f7f1aaa.p, 2042109, G0f7f1aaa.H, G0f7f1aaa.b, d215, X215, V215, 1250143772317548, ok215, allN_ex cut215 i (by omega) h215⟩
  rcases Nat.lt_or_ge i 217 with h216 | h216
  · exact ⟨G40c0156a.p, 2018525, G40c0156a.H, G40c0156a.b, d216, X216, V216, 1250235523501954, ok216, allN_ex cut216 i (by omega) h216⟩
  rcases Nat.lt_or_ge i 218 with h217 | h217
  · exact ⟨G62f17606.p, 2049971, G62f17606.H, G62f17606.b, d217, X217, V217, 1250817412960076, ok217, allN_ex cut217 i (by omega) h217⟩
  rcases Nat.lt_or_ge i 219 with h218 | h218
  · exact ⟨Gfd8cbd1d.p, 2042107, Gfd8cbd1d.H, Gfd8cbd1d.b, d218, X218, V218, 1249876944971182, ok218, allN_ex cut218 i (by omega) h218⟩
  rcases Nat.lt_or_ge i 220 with h219 | h219
  · exact ⟨Gd908e41f.p, 2026379, Gd908e41f.H, Gd908e41f.b, d219, X219, V219, 1250894435032602, ok219, allN_ex cut219 i (by omega) h219⟩
  rcases Nat.lt_or_ge i 221 with h220 | h220
  · exact ⟨G82984577.p, 2049970, G82984577.H, G82984577.b, d220, X220, V220, 1250387008396242, ok220, allN_ex cut220 i (by omega) h220⟩
  rcases Nat.lt_or_ge i 222 with h221 | h221
  · exact ⟨Gb062459c.p, 2018521, Gb062459c.H, Gb062459c.b, d221, X221, V221, 1251223590027974, ok221, allN_ex cut221 i (by omega) h221⟩
  rcases Nat.lt_or_ge i 223 with h222 | h222
  · exact ⟨G54d3ef40.p, 2042111, G54d3ef40.H, G54d3ef40.b, d222, X222, V222, 1250410847983482, ok222, allN_ex cut222 i (by omega) h222⟩
  rcases Nat.lt_or_ge i 224 with h223 | h223
  · exact ⟨Gc0e0adb2.p, 2124839, Gc0e0adb2.H, Gc0e0adb2.b, d223, X223, V223, 1273513649727182, ok223, allN_ex cut223 i (by omega) h223⟩
  omega
/-- the long edges of a minimizer with the hull `row225` -/
theorem list (h07 : Known) : RowList T28.One.R225.adj es K := row_list h07 (T := T) rd rfl rfl rfl cuts auts ht
end T28.HC1.PR225
#print axioms T28.HC1.PR225.list
