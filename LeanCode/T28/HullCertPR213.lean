import T28.HullCertPR213S0
import T28.HullCertPR213S1
import T28.HullCertPR213S2
import T28.HullCertPR213S3
import T28.HullCertPR213S4
import T28.HullCertPR213S5
import T28.HullCertPR213S6
import T28.HullCertPR213S7
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T28.HC1.PR213
open T28.HC1 T28.Face T28.Face.K

theorem cuts : ∀ i < 93, RowCut F E W (T.D i) := by
  intro i hi
  rcases Nat.lt_or_ge i 1 with h0 | h0
  · exact ⟨G7d24bbb4.p, 2018519, G7d24bbb4.H, G7d24bbb4.b, d0, X0, V0, 1251066677861696, ok0, allN_ex cut0 i (by omega) h0⟩
  rcases Nat.lt_or_ge i 2 with h1 | h1
  · exact ⟨Gf32ec84b.p, 2026385, Gf32ec84b.H, Gf32ec84b.b, d1, X1, V1, 1251986166314474, ok1, allN_ex cut1 i (by omega) h1⟩
  rcases Nat.lt_or_ge i 3 with h2 | h2
  · exact ⟨Gd6bc657e.p, 2030317, Gd6bc657e.H, Gd6bc657e.b, d2, X2, V2, 1250607426377074, ok2, allN_ex cut2 i (by omega) h2⟩
  rcases Nat.lt_or_ge i 4 with h3 | h3
  · exact ⟨Gaec3cc86.p, 2018536, Gaec3cc86.H, Gaec3cc86.b, d3, X3, V3, 1248795151291558, ok3, allN_ex cut3 i (by omega) h3⟩
  rcases Nat.lt_or_ge i 5 with h4 | h4
  · exact ⟨G6833349f.p, 2014588, G6833349f.H, G6833349f.b, d4, X4, V4, 1250500047791060, ok4, allN_ex cut4 i (by omega) h4⟩
  rcases Nat.lt_or_ge i 6 with h5 | h5
  · exact ⟨G16772663.p, 2010669, G16772663.H, G16772663.b, d5, X5, V5, 1253049791734870, ok5, allN_ex cut5 i (by omega) h5⟩
  rcases Nat.lt_or_ge i 7 with h6 | h6
  · exact ⟨G150c487a.p, 2018520, G150c487a.H, G150c487a.b, d6, X6, V6, 1251346321606706, ok6, allN_ex cut6 i (by omega) h6⟩
  rcases Nat.lt_or_ge i 8 with h7 | h7
  · exact ⟨G70075e79.p, 2010658, G70075e79.H, G70075e79.b, d7, X7, V7, 1251889530329770, ok7, allN_ex cut7 i (by omega) h7⟩
  rcases Nat.lt_or_ge i 9 with h8 | h8
  · exact ⟨Gbd62df40.p, 2022451, Gbd62df40.H, Gbd62df40.b, d8, X8, V8, 1252399894982498, ok8, allN_ex cut8 i (by omega) h8⟩
  rcases Nat.lt_or_ge i 10 with h9 | h9
  · exact ⟨G87ac8bab.p, 2014591, G87ac8bab.H, G87ac8bab.b, d9, X9, V9, 1251786481781440, ok9, allN_ex cut9 i (by omega) h9⟩
  rcases Nat.lt_or_ge i 11 with h10 | h10
  · exact ⟨G1b671f2b.p, 2014597, G1b671f2b.H, G1b671f2b.b, d10, X10, V10, 1249564115321588, ok10, allN_ex cut10 i (by omega) h10⟩
  rcases Nat.lt_or_ge i 12 with h11 | h11
  · exact ⟨Gbb368652.p, 2018523, Gbb368652.H, Gbb368652.b, d11, X11, V11, 1251650009573120, ok11, allN_ex cut11 i (by omega) h11⟩
  rcases Nat.lt_or_ge i 13 with h12 | h12
  · exact ⟨Gda9a153d.p, 2016556, Gda9a153d.H, Gda9a153d.b, d12, X12, V12, 1250662280917178, ok12, allN_ex cut12 i (by omega) h12⟩
  rcases Nat.lt_or_ge i 14 with h13 | h13
  · exact ⟨Gdc0f8215.p, 2022455, Gdc0f8215.H, Gdc0f8215.b, d13, X13, V13, 1251783151569828, ok13, allN_ex cut13 i (by omega) h13⟩
  rcases Nat.lt_or_ge i 15 with h14 | h14
  · exact ⟨Gdc76f529.p, 2022454, Gdc76f529.H, Gdc76f529.b, d14, X14, V14, 1251658172861624, ok14, allN_ex cut14 i (by omega) h14⟩
  rcases Nat.lt_or_ge i 16 with h15 | h15
  · exact ⟨G92b23d2c.p, 2015568, G92b23d2c.H, G92b23d2c.b, d15, X15, V15, 1251028340010718, ok15, allN_ex cut15 i (by omega) h15⟩
  rcases Nat.lt_or_ge i 17 with h16 | h16
  · exact ⟨G1d28ca2b.p, 2014597, G1d28ca2b.H, G1d28ca2b.b, d16, X16, V16, 1251181130479318, ok16, allN_ex cut16 i (by omega) h16⟩
  rcases Nat.lt_or_ge i 18 with h17 | h17
  · exact ⟨G35cf1a85.p, 2003902, G35cf1a85.H, G35cf1a85.b, d17, X17, V17, 1251723112000028, ok17, allN_ex cut17 i (by omega) h17⟩
  rcases Nat.lt_or_ge i 19 with h18 | h18
  · exact ⟨G485fa843.p, 2010673, G485fa843.H, G485fa843.b, d18, X18, V18, 1252781115925636, ok18, allN_ex cut18 i (by omega) h18⟩
  rcases Nat.lt_or_ge i 20 with h19 | h19
  · exact ⟨G148558cd.p, 2000834, G148558cd.H, G148558cd.b, d19, X19, V19, 1252318786070040, ok19, allN_ex cut19 i (by omega) h19⟩
  rcases Nat.lt_or_ge i 21 with h20 | h20
  · exact ⟨G66c419e4.p, 2022450, G66c419e4.H, G66c419e4.b, d20, X20, V20, 1252074740882332, ok20, allN_ex cut20 i (by omega) h20⟩
  rcases Nat.lt_or_ge i 22 with h21 | h21
  · exact ⟨Gd66871cb.p, 2012219, Gd66871cb.H, Gd66871cb.b, d21, X21, V21, 1249359372932016, ok21, allN_ex cut21 i (by omega) h21⟩
  rcases Nat.lt_or_ge i 23 with h22 | h22
  · exact ⟨G8f2a967a.p, 2009181, G8f2a967a.H, G8f2a967a.b, d22, X22, V22, 1252908612249458, ok22, allN_ex cut22 i (by omega) h22⟩
  rcases Nat.lt_or_ge i 24 with h23 | h23
  · exact ⟨G87129188.p, 1983804, G87129188.H, G87129188.b, d23, X23, V23, 1249372130235890, ok23, allN_ex cut23 i (by omega) h23⟩
  rcases Nat.lt_or_ge i 25 with h24 | h24
  · exact ⟨G7a7e232e.p, 2016075, G7a7e232e.H, G7a7e232e.b, d24, X24, V24, 1250745023710024, ok24, allN_ex cut24 i (by omega) h24⟩
  rcases Nat.lt_or_ge i 26 with h25 | h25
  · exact ⟨Gee63eebb.p, 1987072, Gee63eebb.H, Gee63eebb.b, d25, X25, V25, 1253870050163104, ok25, allN_ex cut25 i (by omega) h25⟩
  rcases Nat.lt_or_ge i 27 with h26 | h26
  · exact ⟨G32b9075a.p, 1989053, G32b9075a.H, G32b9075a.b, d26, X26, V26, 1250019899999874, ok26, allN_ex cut26 i (by omega) h26⟩
  rcases Nat.lt_or_ge i 28 with h27 | h27
  · exact ⟨G3e87af69.p, 2001369, G3e87af69.H, G3e87af69.b, d27, X27, V27, 1249745984245916, ok27, allN_ex cut27 i (by omega) h27⟩
  rcases Nat.lt_or_ge i 29 with h28 | h28
  · exact ⟨G5bb5bb54.p, 1994933, G5bb5bb54.H, G5bb5bb54.b, d28, X28, V28, 1253337036499922, ok28, allN_ex cut28 i (by omega) h28⟩
  rcases Nat.lt_or_ge i 30 with h29 | h29
  · exact ⟨G391fc425.p, 2004116, G391fc425.H, G391fc425.b, d29, X29, V29, 1248940069250730, ok29, allN_ex cut29 i (by omega) h29⟩
  rcases Nat.lt_or_ge i 31 with h30 | h30
  · exact ⟨G8208cbfc.p, 2038180, G8208cbfc.H, G8208cbfc.b, d30, X30, V30, 1252161188673356, ok30, allN_ex cut30 i (by omega) h30⟩
  rcases Nat.lt_or_ge i 32 with h31 | h31
  · exact ⟨Gbbee3883.p, 2026381, Gbbee3883.H, Gbbee3883.b, d31, X31, V31, 1251750966424892, ok31, allN_ex cut31 i (by omega) h31⟩
  rcases Nat.lt_or_ge i 33 with h32 | h32
  · exact ⟨G78e76573.p, 2042111, G78e76573.H, G78e76573.b, d32, X32, V32, 1250219606963526, ok32, allN_ex cut32 i (by omega) h32⟩
  rcases Nat.lt_or_ge i 34 with h33 | h33
  · exact ⟨G198c6159.p, 2010658, G198c6159.H, G198c6159.b, d33, X33, V33, 1251021932697428, ok33, allN_ex cut33 i (by omega) h33⟩
  rcases Nat.lt_or_ge i 35 with h34 | h34
  · exact ⟨Gd94cdb43.p, 2026383, Gd94cdb43.H, Gd94cdb43.b, d34, X34, V34, 1251442340304138, ok34, allN_ex cut34 i (by omega) h34⟩
  rcases Nat.lt_or_ge i 36 with h35 | h35
  · exact ⟨Gfddfd052.p, 2034248, Gfddfd052.H, Gfddfd052.b, d35, X35, V35, 1249513392240970, ok35, allN_ex cut35 i (by omega) h35⟩
  rcases Nat.lt_or_ge i 37 with h36 | h36
  · exact ⟨Gfc5d8585.p, 2018521, Gfc5d8585.H, Gfc5d8585.b, d36, X36, V36, 1251333390671836, ok36, allN_ex cut36 i (by omega) h36⟩
  rcases Nat.lt_or_ge i 38 with h37 | h37
  · exact ⟨Gbfd64da0.p, 2034247, Gbfd64da0.H, Gbfd64da0.b, d37, X37, V37, 1250773800280014, ok37, allN_ex cut37 i (by omega) h37⟩
  rcases Nat.lt_or_ge i 39 with h38 | h38
  · exact ⟨G297899b3.p, 2034243, G297899b3.H, G297899b3.b, d38, X38, V38, 1253303331184628, ok38, allN_ex cut38 i (by omega) h38⟩
  rcases Nat.lt_or_ge i 40 with h39 | h39
  · exact ⟨Gc32a10c1.p, 2026383, Gc32a10c1.H, Gc32a10c1.b, d39, X39, V39, 1251745402888102, ok39, allN_ex cut39 i (by omega) h39⟩
  rcases Nat.lt_or_ge i 41 with h40 | h40
  · exact ⟨Gc0c6e4eb.p, 2034244, Gc0c6e4eb.H, Gc0c6e4eb.b, d40, X40, V40, 1251352082615358, ok40, allN_ex cut40 i (by omega) h40⟩
  rcases Nat.lt_or_ge i 42 with h41 | h41
  · exact ⟨G756baf66.p, 2034247, G756baf66.H, G756baf66.b, d41, X41, V41, 1251087730584156, ok41, allN_ex cut41 i (by omega) h41⟩
  rcases Nat.lt_or_ge i 43 with h42 | h42
  · exact ⟨G202ae91f.p, 2034245, G202ae91f.H, G202ae91f.b, d42, X42, V42, 1250118684776440, ok42, allN_ex cut42 i (by omega) h42⟩
  rcases Nat.lt_or_ge i 44 with h43 | h43
  · exact ⟨G89c7ac9a.p, 2034247, G89c7ac9a.H, G89c7ac9a.b, d43, X43, V43, 1250224541417540, ok43, allN_ex cut43 i (by omega) h43⟩
  rcases Nat.lt_or_ge i 45 with h44 | h44
  · exact ⟨G9a034235.p, 2010660, G9a034235.H, G9a034235.b, d44, X44, V44, 1249563299652384, ok44, allN_ex cut44 i (by omega) h44⟩
  rcases Nat.lt_or_ge i 46 with h45 | h45
  · exact ⟨Ga6f72823.p, 2010660, Ga6f72823.H, Ga6f72823.b, d45, X45, V45, 1251667296604322, ok45, allN_ex cut45 i (by omega) h45⟩
  rcases Nat.lt_or_ge i 47 with h46 | h46
  · exact ⟨Gbbb7fa12.p, 2018520, Gbbb7fa12.H, Gbbb7fa12.b, d46, X46, V46, 1250178946163290, ok46, allN_ex cut46 i (by omega) h46⟩
  rcases Nat.lt_or_ge i 48 with h47 | h47
  · exact ⟨G26ea73ec.p, 2042107, G26ea73ec.H, G26ea73ec.b, d47, X47, V47, 1251001920293590, ok47, allN_ex cut47 i (by omega) h47⟩
  rcases Nat.lt_or_ge i 49 with h48 | h48
  · exact ⟨G2a360f3e.p, 2042108, G2a360f3e.H, G2a360f3e.b, d48, X48, V48, 1250359671746272, ok48, allN_ex cut48 i (by omega) h48⟩
  rcases Nat.lt_or_ge i 50 with h49 | h49
  · exact ⟨Gdb3b3d33.p, 2018522, Gdb3b3d33.H, Gdb3b3d33.b, d49, X49, V49, 1251271842717270, ok49, allN_ex cut49 i (by omega) h49⟩
  rcases Nat.lt_or_ge i 51 with h50 | h50
  · exact ⟨Gcc506356.p, 2049972, Gcc506356.H, Gcc506356.b, d50, X50, V50, 1251931877388244, ok50, allN_ex cut50 i (by omega) h50⟩
  rcases Nat.lt_or_ge i 52 with h51 | h51
  · exact ⟨G09046b0b.p, 1932385, G09046b0b.H, G09046b0b.b, d51, X51, V51, 1250065796501840, ok51, allN_ex cut51 i (by omega) h51⟩
  rcases Nat.lt_or_ge i 53 with h52 | h52
  · exact ⟨Ga5a118f1.p, 2034245, Ga5a118f1.H, Ga5a118f1.b, d52, X52, V52, 1250004881085292, ok52, allN_ex cut52 i (by omega) h52⟩
  rcases Nat.lt_or_ge i 54 with h53 | h53
  · exact ⟨Gbc8b723b.p, 2026390, Gbc8b723b.H, Gbc8b723b.b, d53, X53, V53, 1249419991151678, ok53, allN_ex cut53 i (by omega) h53⟩
  rcases Nat.lt_or_ge i 55 with h54 | h54
  · exact ⟨G2dcf978a.p, 2042109, G2dcf978a.H, G2dcf978a.b, d54, X54, V54, 1250707246930774, ok54, allN_ex cut54 i (by omega) h54⟩
  rcases Nat.lt_or_ge i 56 with h55 | h55
  · exact ⟨G0b14a417.p, 2042110, G0b14a417.H, G0b14a417.b, d55, X55, V55, 1250392927634658, ok55, allN_ex cut55 i (by omega) h55⟩
  rcases Nat.lt_or_ge i 57 with h56 | h56
  · exact ⟨G57c506a6.p, 2049974, G57c506a6.H, G57c506a6.b, d56, X56, V56, 1249509536015324, ok56, allN_ex cut56 i (by omega) h56⟩
  rcases Nat.lt_or_ge i 58 with h57 | h57
  · exact ⟨G60ba3490.p, 2018518, G60ba3490.H, G60ba3490.b, d57, X57, V57, 1251532572297500, ok57, allN_ex cut57 i (by omega) h57⟩
  rcases Nat.lt_or_ge i 59 with h58 | h58
  · exact ⟨G5d3d6abc.p, 2034247, G5d3d6abc.H, G5d3d6abc.b, d58, X58, V58, 1250910889518216, ok58, allN_ex cut58 i (by omega) h58⟩
  rcases Nat.lt_or_ge i 60 with h59 | h59
  · exact ⟨G0ee6008a.p, 2026378, G0ee6008a.H, G0ee6008a.b, d59, X59, V59, 1250580113793678, ok59, allN_ex cut59 i (by omega) h59⟩
  rcases Nat.lt_or_ge i 61 with h60 | h60
  · exact ⟨Gad3502e4.p, 2034245, Gad3502e4.H, Gad3502e4.b, d60, X60, V60, 1251493151176922, ok60, allN_ex cut60 i (by omega) h60⟩
  rcases Nat.lt_or_ge i 62 with h61 | h61
  · exact ⟨Gddb8e806.p, 2042108, Gddb8e806.H, Gddb8e806.b, d61, X61, V61, 1250584613167900, ok61, allN_ex cut61 i (by omega) h61⟩
  rcases Nat.lt_or_ge i 63 with h62 | h62
  · exact ⟨Gda701ce8.p, 2034248, Gda701ce8.H, Gda701ce8.b, d62, X62, V62, 1252006770170628, ok62, allN_ex cut62 i (by omega) h62⟩
  rcases Nat.lt_or_ge i 64 with h63 | h63
  · exact ⟨Gd3d0779d.p, 2026385, Gd3d0779d.H, Gd3d0779d.b, d63, X63, V63, 1251010767010924, ok63, allN_ex cut63 i (by omega) h63⟩
  rcases Nat.lt_or_ge i 65 with h64 | h64
  · exact ⟨Gc4425c61.p, 1934263, Gc4425c61.H, Gc4425c61.b, d64, X64, V64, 1249922320118188, ok64, allN_ex cut64 i (by omega) h64⟩
  rcases Nat.lt_or_ge i 66 with h65 | h65
  · exact ⟨G2d55b9c2.p, 2026382, G2d55b9c2.H, G2d55b9c2.b, d65, X65, V65, 1251537647588826, ok65, allN_ex cut65 i (by omega) h65⟩
  rcases Nat.lt_or_ge i 67 with h66 | h66
  · exact ⟨G49611531.p, 2026381, G49611531.H, G49611531.b, d66, X66, V66, 1250278311247486, ok66, allN_ex cut66 i (by omega) h66⟩
  rcases Nat.lt_or_ge i 68 with h67 | h67
  · exact ⟨Gedbf8f97.p, 2034244, Gedbf8f97.H, Gedbf8f97.b, d67, X67, V67, 1252567253362400, ok67, allN_ex cut67 i (by omega) h67⟩
  rcases Nat.lt_or_ge i 69 with h68 | h68
  · exact ⟨G808167de.p, 1983849, G808167de.H, G808167de.b, d68, X68, V68, 1251608600497272, ok68, allN_ex cut68 i (by omega) h68⟩
  rcases Nat.lt_or_ge i 70 with h69 | h69
  · exact ⟨G6dfce3ba.p, 2034244, G6dfce3ba.H, G6dfce3ba.b, d69, X69, V69, 1250637410353194, ok69, allN_ex cut69 i (by omega) h69⟩
  rcases Nat.lt_or_ge i 71 with h70 | h70
  · exact ⟨G66956958.p, 2042108, G66956958.H, G66956958.b, d70, X70, V70, 1250682315216526, ok70, allN_ex cut70 i (by omega) h70⟩
  rcases Nat.lt_or_ge i 72 with h71 | h71
  · exact ⟨G88b2c9ac.p, 2042106, G88b2c9ac.H, G88b2c9ac.b, d71, X71, V71, 1251924958498210, ok71, allN_ex cut71 i (by omega) h71⟩
  rcases Nat.lt_or_ge i 73 with h72 | h72
  · exact ⟨G0a92362f.p, 2049971, G0a92362f.H, G0a92362f.b, d72, X72, V72, 1250939721789586, ok72, allN_ex cut72 i (by omega) h72⟩
  rcases Nat.lt_or_ge i 74 with h73 | h73
  · exact ⟨G857c1fdc.p, 1916603, G857c1fdc.H, G857c1fdc.b, d73, X73, V73, 1249912371766054, ok73, allN_ex cut73 i (by omega) h73⟩
  rcases Nat.lt_or_ge i 75 with h74 | h74
  · exact ⟨G08deb1a5.p, 1916861, G08deb1a5.H, G08deb1a5.b, d74, X74, V74, 1250376174857232, ok74, allN_ex cut74 i (by omega) h74⟩
  rcases Nat.lt_or_ge i 76 with h75 | h75
  · exact ⟨G88f68298.p, 1981627, G88f68298.H, G88f68298.b, d75, X75, V75, 1252207084318452, ok75, allN_ex cut75 i (by omega) h75⟩
  rcases Nat.lt_or_ge i 77 with h76 | h76
  · exact ⟨Gc81b69d2.p, 2042106, Gc81b69d2.H, Gc81b69d2.b, d76, X76, V76, 1250931254433248, ok76, allN_ex cut76 i (by omega) h76⟩
  rcases Nat.lt_or_ge i 78 with h77 | h77
  · exact ⟨G058e376b.p, 2042107, G058e376b.H, G058e376b.b, d77, X77, V77, 1251578480316244, ok77, allN_ex cut77 i (by omega) h77⟩
  rcases Nat.lt_or_ge i 79 with h78 | h78
  · exact ⟨Gd5694c3b.p, 2042107, Gd5694c3b.H, Gd5694c3b.b, d78, X78, V78, 1251568355962004, ok78, allN_ex cut78 i (by omega) h78⟩
  rcases Nat.lt_or_ge i 80 with h79 | h79
  · exact ⟨G03051061.p, 2034245, G03051061.H, G03051061.b, d79, X79, V79, 1250996709484126, ok79, allN_ex cut79 i (by omega) h79⟩
  rcases Nat.lt_or_ge i 81 with h80 | h80
  · exact ⟨Gcd3d4b66.p, 2042106, Gcd3d4b66.H, Gcd3d4b66.b, d80, X80, V80, 1250229491953242, ok80, allN_ex cut80 i (by omega) h80⟩
  rcases Nat.lt_or_ge i 82 with h81 | h81
  · exact ⟨Ged640c1f.p, 2026383, Ged640c1f.H, Ged640c1f.b, d81, X81, V81, 1250398020439984, ok81, allN_ex cut81 i (by omega) h81⟩
  rcases Nat.lt_or_ge i 83 with h82 | h82
  · exact ⟨G1f2568c9.p, 2049972, G1f2568c9.H, G1f2568c9.b, d82, X82, V82, 1251167791518466, ok82, allN_ex cut82 i (by omega) h82⟩
  rcases Nat.lt_or_ge i 84 with h83 | h83
  · exact ⟨Gad2a707a.p, 2026378, Gad2a707a.H, Gad2a707a.b, d83, X83, V83, 1251117354015210, ok83, allN_ex cut83 i (by omega) h83⟩
  rcases Nat.lt_or_ge i 85 with h84 | h84
  · exact ⟨G78b9fb55.p, 2034241, G78b9fb55.H, G78b9fb55.b, d84, X84, V84, 1250787890806240, ok84, allN_ex cut84 i (by omega) h84⟩
  rcases Nat.lt_or_ge i 86 with h85 | h85
  · exact ⟨G96c70fa0.p, 2034246, G96c70fa0.H, G96c70fa0.b, d85, X85, V85, 1249447271457878, ok85, allN_ex cut85 i (by omega) h85⟩
  rcases Nat.lt_or_ge i 87 with h86 | h86
  · exact ⟨G2b2174dd.p, 2042106, G2b2174dd.H, G2b2174dd.b, d86, X86, V86, 1250394053739876, ok86, allN_ex cut86 i (by omega) h86⟩
  rcases Nat.lt_or_ge i 88 with h87 | h87
  · exact ⟨G7b147382.p, 1981556, G7b147382.H, G7b147382.b, d87, X87, V87, 1253012760304910, ok87, allN_ex cut87 i (by omega) h87⟩
  rcases Nat.lt_or_ge i 89 with h88 | h88
  · exact ⟨G6f3e9ca8.p, 1976720, G6f3e9ca8.H, G6f3e9ca8.b, d88, X88, V88, 1252546151291522, ok88, allN_ex cut88 i (by omega) h88⟩
  rcases Nat.lt_or_ge i 90 with h89 | h89
  · exact ⟨G8275da56.p, 2033628, G8275da56.H, G8275da56.b, d89, X89, V89, 1261106769090794, ok89, allN_ex cut89 i (by omega) h89⟩
  rcases Nat.lt_or_ge i 91 with h90 | h90
  · exact ⟨Gd7d47a8e.p, 2028275, Gd7d47a8e.H, Gd7d47a8e.b, d90, X90, V90, 1260539190360586, ok90, allN_ex cut90 i (by omega) h90⟩
  rcases Nat.lt_or_ge i 92 with h91 | h91
  · exact ⟨G69a03bd4.p, 1920306, G69a03bd4.H, G69a03bd4.b, d91, X91, V91, 1250280222225548, ok91, allN_ex cut91 i (by omega) h91⟩
  rcases Nat.lt_or_ge i 93 with h92 | h92
  · exact ⟨G4325a3ab.p, 1920494, G4325a3ab.H, G4325a3ab.b, d92, X92, V92, 1250711405870678, ok92, allN_ex cut92 i (by omega) h92⟩
  omega
/-- the long edges of a minimizer with the hull `row213` -/
theorem list (h07 : Known) : RowList T28.One.R213.adj es K := row_list h07 (T := T) rd rfl rfl rfl cuts auts ht
end T28.HC1.PR213
#print axioms T28.HC1.PR213.list
