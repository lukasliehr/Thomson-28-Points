import T28.HullCertPR211S0
import T28.HullCertPR211S1
import T28.HullCertPR211S2
import T28.HullCertPR211S3
import T28.HullCertPR211S4
import T28.HullCertPR211S5
import T28.HullCertPR211S6
import T28.HullCertPR211S7
import T28.HullCertPR211S8
import T28.HullCertPR211S9
import T28.HullCertPR211S10
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T28.HC1.PR211
open T28.HC1 T28.Face T28.Face.K

theorem cuts : ∀ i < 129, RowCut F E W (T.D i) := by
  intro i hi
  rcases Nat.lt_or_ge i 1 with h0 | h0
  · exact ⟨Gddb90870.p, 2014592, Gddb90870.H, Gddb90870.b, d0, X0, V0, 1251920425281312, ok0, allN_ex cut0 i (by omega) h0⟩
  rcases Nat.lt_or_ge i 2 with h1 | h1
  · exact ⟨Ga7516f38.p, 1987069, Ga7516f38.H, Ga7516f38.b, d1, X1, V1, 1253900538234928, ok1, allN_ex cut1 i (by omega) h1⟩
  rcases Nat.lt_or_ge i 3 with h2 | h2
  · exact ⟨Gc75b6100.p, 2018521, Gc75b6100.H, Gc75b6100.b, d2, X2, V2, 1253976846907690, ok2, allN_ex cut2 i (by omega) h2⟩
  rcases Nat.lt_or_ge i 4 with h3 | h3
  · exact ⟨G229aca90.p, 2014588, G229aca90.H, G229aca90.b, d3, X3, V3, 1254101752117196, ok3, allN_ex cut3 i (by omega) h3⟩
  rcases Nat.lt_or_ge i 5 with h4 | h4
  · exact ⟨Gd8ec9f72.p, 2014897, Gd8ec9f72.H, Gd8ec9f72.b, d4, X4, V4, 1252807061502062, ok4, allN_ex cut4 i (by omega) h4⟩
  rcases Nat.lt_or_ge i 6 with h5 | h5
  · exact ⟨G666d442a.p, 2002399, G666d442a.H, G666d442a.b, d5, X5, V5, 1252074593889080, ok5, allN_ex cut5 i (by omega) h5⟩
  rcases Nat.lt_or_ge i 7 with h6 | h6
  · exact ⟨Gd8e71790.p, 2010664, Gd8e71790.H, Gd8e71790.b, d6, X6, V6, 1251924808250588, ok6, allN_ex cut6 i (by omega) h6⟩
  rcases Nat.lt_or_ge i 8 with h7 | h7
  · exact ⟨Ge8c4f545.p, 1987067, Ge8c4f545.H, Ge8c4f545.b, d7, X7, V7, 1253868622304560, ok7, allN_ex cut7 i (by omega) h7⟩
  rcases Nat.lt_or_ge i 9 with h8 | h8
  · exact ⟨Ga191db4f.p, 1994935, Ga191db4f.H, Ga191db4f.b, d8, X8, V8, 1252981899966184, ok8, allN_ex cut8 i (by omega) h8⟩
  rcases Nat.lt_or_ge i 10 with h9 | h9
  · exact ⟨G8b9c7d93.p, 2002791, G8b9c7d93.H, G8b9c7d93.b, d9, X9, V9, 1255279107245418, ok9, allN_ex cut9 i (by omega) h9⟩
  rcases Nat.lt_or_ge i 11 with h10 | h10
  · exact ⟨G4b99d1d2.p, 1990999, G4b99d1d2.H, G4b99d1d2.b, d10, X10, V10, 1255445267783472, ok10, allN_ex cut10 i (by omega) h10⟩
  rcases Nat.lt_or_ge i 12 with h11 | h11
  · exact ⟨G56a18fde.p, 2006726, G56a18fde.H, G56a18fde.b, d11, X11, V11, 1253064935549332, ok11, allN_ex cut11 i (by omega) h11⟩
  rcases Nat.lt_or_ge i 13 with h12 | h12
  · exact ⟨G5237246c.p, 1991008, G5237246c.H, G5237246c.b, d12, X12, V12, 1255242348819014, ok12, allN_ex cut12 i (by omega) h12⟩
  rcases Nat.lt_or_ge i 14 with h13 | h13
  · exact ⟨G13332d6d.p, 2002791, G13332d6d.H, G13332d6d.b, d13, X13, V13, 1255370824596696, ok13, allN_ex cut13 i (by omega) h13⟩
  rcases Nat.lt_or_ge i 15 with h14 | h14
  · exact ⟨Gda8472c4.p, 1994940, Gda8472c4.H, Gda8472c4.b, d14, X14, V14, 1253074146768482, ok14, allN_ex cut14 i (by omega) h14⟩
  rcases Nat.lt_or_ge i 16 with h15 | h15
  · exact ⟨G0b857aef.p, 1994934, G0b857aef.H, G0b857aef.b, d15, X15, V15, 1253322250055578, ok15, allN_ex cut15 i (by omega) h15⟩
  rcases Nat.lt_or_ge i 17 with h16 | h16
  · exact ⟨Gf69353b5.p, 1998858, Gf69353b5.H, Gf69353b5.b, d16, X16, V16, 1253701725669956, ok16, allN_ex cut16 i (by omega) h16⟩
  rcases Nat.lt_or_ge i 18 with h17 | h17
  · exact ⟨G0157dabf.p, 1994929, G0157dabf.H, G0157dabf.b, d17, X17, V17, 1255245942481142, ok17, allN_ex cut17 i (by omega) h17⟩
  rcases Nat.lt_or_ge i 19 with h18 | h18
  · exact ⟨G582bc36e.p, 1990997, G582bc36e.H, G582bc36e.b, d18, X18, V18, 1254891142129418, ok18, allN_ex cut18 i (by omega) h18⟩
  rcases Nat.lt_or_ge i 20 with h19 | h19
  · exact ⟨G6e919f83.p, 1991184, G6e919f83.H, G6e919f83.b, d19, X19, V19, 1254354005165250, ok19, allN_ex cut19 i (by omega) h19⟩
  rcases Nat.lt_or_ge i 21 with h20 | h20
  · exact ⟨Ga37c9ed8.p, 2009960, Ga37c9ed8.H, Ga37c9ed8.b, d20, X20, V20, 1251683659104098, ok20, allN_ex cut20 i (by omega) h20⟩
  rcases Nat.lt_or_ge i 22 with h21 | h21
  · exact ⟨Gbd9156d4.p, 1991029, Gbd9156d4.H, Gbd9156d4.b, d21, X21, V21, 1252052177452772, ok21, allN_ex cut21 i (by omega) h21⟩
  rcases Nat.lt_or_ge i 23 with h22 | h22
  · exact ⟨Gd653ba0c.p, 1994930, Gd653ba0c.H, Gd653ba0c.b, d22, X22, V22, 1255376662937694, ok22, allN_ex cut22 i (by omega) h22⟩
  rcases Nat.lt_or_ge i 24 with h23 | h23
  · exact ⟨G0c8cb409.p, 2007494, G0c8cb409.H, G0c8cb409.b, d23, X23, V23, 1252913251108956, ok23, allN_ex cut23 i (by omega) h23⟩
  rcases Nat.lt_or_ge i 25 with h24 | h24
  · exact ⟨G9b7b2df7.p, 1990994, G9b7b2df7.H, G9b7b2df7.b, d24, X24, V24, 1255335955666418, ok24, allN_ex cut24 i (by omega) h24⟩
  rcases Nat.lt_or_ge i 26 with h25 | h25
  · exact ⟨G11f6e62c.p, 1994932, G11f6e62c.H, G11f6e62c.b, d25, X25, V25, 1256830363126908, ok25, allN_ex cut25 i (by omega) h25⟩
  rcases Nat.lt_or_ge i 27 with h26 | h26
  · exact ⟨G5e5d6c07.p, 2007675, G5e5d6c07.H, G5e5d6c07.b, d26, X26, V26, 1251601782840790, ok26, allN_ex cut26 i (by omega) h26⟩
  rcases Nat.lt_or_ge i 28 with h27 | h27
  · exact ⟨Gdf26731a.p, 2000727, Gdf26731a.H, Gdf26731a.b, d27, X27, V27, 1251584727948754, ok27, allN_ex cut27 i (by omega) h27⟩
  rcases Nat.lt_or_ge i 29 with h28 | h28
  · exact ⟨G8c2ee31d.p, 1991816, G8c2ee31d.H, G8c2ee31d.b, d28, X28, V28, 1254061726300414, ok28, allN_ex cut28 i (by omega) h28⟩
  rcases Nat.lt_or_ge i 30 with h29 | h29
  · exact ⟨Ge601a5e5.p, 1981698, Ge601a5e5.H, Ge601a5e5.b, d29, X29, V29, 1257276133205438, ok29, allN_ex cut29 i (by omega) h29⟩
  rcases Nat.lt_or_ge i 31 with h30 | h30
  · exact ⟨Gf837b21e.p, 1997154, Gf837b21e.H, Gf837b21e.b, d30, X30, V30, 1256382484445770, ok30, allN_ex cut30 i (by omega) h30⟩
  rcases Nat.lt_or_ge i 32 with h31 | h31
  · exact ⟨G1eaade5c.p, 2006726, G1eaade5c.H, G1eaade5c.b, d31, X31, V31, 1251882682558028, ok31, allN_ex cut31 i (by omega) h31⟩
  rcases Nat.lt_or_ge i 33 with h32 | h32
  · exact ⟨G8c6ec2d4.p, 2002795, G8c6ec2d4.H, G8c6ec2d4.b, d32, X32, V32, 1253581582201896, ok32, allN_ex cut32 i (by omega) h32⟩
  rcases Nat.lt_or_ge i 34 with h33 | h33
  · exact ⟨G8b3615d4.p, 1991497, G8b3615d4.H, G8b3615d4.b, d33, X33, V33, 1251881957524376, ok33, allN_ex cut33 i (by omega) h33⟩
  rcases Nat.lt_or_ge i 35 with h34 | h34
  · exact ⟨G06ca5276.p, 1979204, G06ca5276.H, G06ca5276.b, d34, X34, V34, 1254307101894108, ok34, allN_ex cut34 i (by omega) h34⟩
  rcases Nat.lt_or_ge i 36 with h35 | h35
  · exact ⟨G6a172ebe.p, 1988692, G6a172ebe.H, G6a172ebe.b, d35, X35, V35, 1251635766971012, ok35, allN_ex cut35 i (by omega) h35⟩
  rcases Nat.lt_or_ge i 37 with h36 | h36
  · exact ⟨Ga2f5b9da.p, 2000829, Ga2f5b9da.H, Ga2f5b9da.b, d36, X36, V36, 1252087228815692, ok36, allN_ex cut36 i (by omega) h36⟩
  rcases Nat.lt_or_ge i 38 with h37 | h37
  · exact ⟨G1db39cbb.p, 1987065, G1db39cbb.H, G1db39cbb.b, d37, X37, V37, 1254709641210546, ok37, allN_ex cut37 i (by omega) h37⟩
  rcases Nat.lt_or_ge i 39 with h38 | h38
  · exact ⟨G84b3ed11.p, 1984681, G84b3ed11.H, G84b3ed11.b, d38, X38, V38, 1251603049133048, ok38, allN_ex cut38 i (by omega) h38⟩
  rcases Nat.lt_or_ge i 40 with h39 | h39
  · exact ⟨G52f21f95.p, 1985104, G52f21f95.H, G52f21f95.b, d39, X39, V39, 1255301622721450, ok39, allN_ex cut39 i (by omega) h39⟩
  rcases Nat.lt_or_ge i 41 with h40 | h40
  · exact ⟨G05905b72.p, 1989785, G05905b72.H, G05905b72.b, d40, X40, V40, 1251739235957822, ok40, allN_ex cut40 i (by omega) h40⟩
  rcases Nat.lt_or_ge i 42 with h41 | h41
  · exact ⟨Geec34bca.p, 1987068, Geec34bca.H, Geec34bca.b, d41, X41, V41, 1254952597299754, ok41, allN_ex cut41 i (by omega) h41⟩
  rcases Nat.lt_or_ge i 43 with h42 | h42
  · exact ⟨G267181f4.p, 1999355, G267181f4.H, G267181f4.b, d42, X42, V42, 1251942903972218, ok42, allN_ex cut42 i (by omega) h42⟩
  rcases Nat.lt_or_ge i 44 with h43 | h43
  · exact ⟨G7b0a1f1b.p, 1955267, G7b0a1f1b.H, G7b0a1f1b.b, d43, X43, V43, 1253457346883934, ok43, allN_ex cut43 i (by omega) h43⟩
  rcases Nat.lt_or_ge i 45 with h44 | h44
  · exact ⟨Gc4611055.p, 1983143, Gc4611055.H, Gc4611055.b, d44, X44, V44, 1253981507335126, ok44, allN_ex cut44 i (by omega) h44⟩
  rcases Nat.lt_or_ge i 46 with h45 | h45
  · exact ⟨G3f263fa1.p, 1983249, G3f263fa1.H, G3f263fa1.b, d45, X45, V45, 1251644529333586, ok45, allN_ex cut45 i (by omega) h45⟩
  rcases Nat.lt_or_ge i 47 with h46 | h46
  · exact ⟨Ga8b377d4.p, 2016555, Ga8b377d4.H, Ga8b377d4.b, d46, X46, V46, 1251654800767052, ok46, allN_ex cut46 i (by omega) h46⟩
  rcases Nat.lt_or_ge i 48 with h47 | h47
  · exact ⟨G285bec6f.p, 1979203, G285bec6f.H, G285bec6f.b, d47, X47, V47, 1253987055758594, ok47, allN_ex cut47 i (by omega) h47⟩
  rcases Nat.lt_or_ge i 49 with h48 | h48
  · exact ⟨Gab1c435f.p, 1990954, Gab1c435f.H, Gab1c435f.b, d48, X48, V48, 1253011811348986, ok48, allN_ex cut48 i (by omega) h48⟩
  rcases Nat.lt_or_ge i 50 with h49 | h49
  · exact ⟨G0f1dc798.p, 1997132, G0f1dc798.H, G0f1dc798.b, d49, X49, V49, 1251954324365580, ok49, allN_ex cut49 i (by omega) h49⟩
  rcases Nat.lt_or_ge i 51 with h50 | h50
  · exact ⟨Gdfc68fda.p, 2008081, Gdfc68fda.H, Gdfc68fda.b, d50, X50, V50, 1253914289385796, ok50, allN_ex cut50 i (by omega) h50⟩
  rcases Nat.lt_or_ge i 52 with h51 | h51
  · exact ⟨G04ae804f.p, 1965442, G04ae804f.H, G04ae804f.b, d51, X51, V51, 1254186313926990, ok51, allN_ex cut51 i (by omega) h51⟩
  rcases Nat.lt_or_ge i 53 with h52 | h52
  · exact ⟨Gc5f03e24.p, 1930959, Gc5f03e24.H, Gc5f03e24.b, d52, X52, V52, 1252969015577660, ok52, allN_ex cut52 i (by omega) h52⟩
  rcases Nat.lt_or_ge i 54 with h53 | h53
  · exact ⟨G3c149c29.p, 1931873, G3c149c29.H, G3c149c29.b, d53, X53, V53, 1253017135853766, ok53, allN_ex cut53 i (by omega) h53⟩
  rcases Nat.lt_or_ge i 55 with h54 | h54
  · exact ⟨Ged94c0f9.p, 1982083, Ged94c0f9.H, Ged94c0f9.b, d54, X54, V54, 1257126592673850, ok54, allN_ex cut54 i (by omega) h54⟩
  rcases Nat.lt_or_ge i 56 with h55 | h55
  · exact ⟨G78e2c94a.p, 1987363, G78e2c94a.H, G78e2c94a.b, d55, X55, V55, 1253779380974032, ok55, allN_ex cut55 i (by omega) h55⟩
  rcases Nat.lt_or_ge i 57 with h56 | h56
  · exact ⟨G8482cb62.p, 2010652, G8482cb62.H, G8482cb62.b, d56, X56, V56, 1255099472367562, ok56, allN_ex cut56 i (by omega) h56⟩
  rcases Nat.lt_or_ge i 58 with h57 | h57
  · exact ⟨G53904b99.p, 2022457, G53904b99.H, G53904b99.b, d57, X57, V57, 1252244444658350, ok57, allN_ex cut57 i (by omega) h57⟩
  rcases Nat.lt_or_ge i 59 with h58 | h58
  · exact ⟨G5d632ac3.p, 1942281, G5d632ac3.H, G5d632ac3.b, d58, X58, V58, 1252481062366320, ok58, allN_ex cut58 i (by omega) h58⟩
  rcases Nat.lt_or_ge i 60 with h59 | h59
  · exact ⟨G972345f3.p, 2030317, G972345f3.H, G972345f3.b, d59, X59, V59, 1251667515659984, ok59, allN_ex cut59 i (by omega) h59⟩
  rcases Nat.lt_or_ge i 61 with h60 | h60
  · exact ⟨G4801d7a1.p, 1998858, G4801d7a1.H, G4801d7a1.b, d60, X60, V60, 1255245993512360, ok60, allN_ex cut60 i (by omega) h60⟩
  rcases Nat.lt_or_ge i 62 with h61 | h61
  · exact ⟨Gf1a832b7.p, 2022453, Gf1a832b7.H, Gf1a832b7.b, d61, X61, V61, 1252171096674508, ok61, allN_ex cut61 i (by omega) h61⟩
  rcases Nat.lt_or_ge i 63 with h62 | h62
  · exact ⟨G9dc433dd.p, 1978700, G9dc433dd.H, G9dc433dd.b, d62, X62, V62, 1251519420911168, ok62, allN_ex cut62 i (by omega) h62⟩
  rcases Nat.lt_or_ge i 64 with h63 | h63
  · exact ⟨Ge6aaf68f.p, 1979995, Ge6aaf68f.H, Ge6aaf68f.b, d63, X63, V63, 1258439690296876, ok63, allN_ex cut63 i (by omega) h63⟩
  rcases Nat.lt_or_ge i 65 with h64 | h64
  · exact ⟨G1f70a27d.p, 2034248, G1f70a27d.H, G1f70a27d.b, d64, X64, V64, 1251292550954134, ok64, allN_ex cut64 i (by omega) h64⟩
  rcases Nat.lt_or_ge i 66 with h65 | h65
  · exact ⟨G8d3fbd47.p, 1989186, G8d3fbd47.H, G8d3fbd47.b, d65, X65, V65, 1253791745800058, ok65, allN_ex cut65 i (by omega) h65⟩
  rcases Nat.lt_or_ge i 67 with h66 | h66
  · exact ⟨Gf5916493.p, 1956298, Gf5916493.H, Gf5916493.b, d66, X66, V66, 1251604153261388, ok66, allN_ex cut66 i (by omega) h66⟩
  rcases Nat.lt_or_ge i 68 with h67 | h67
  · exact ⟨G00b04e84.p, 1917911, G00b04e84.H, G00b04e84.b, d67, X67, V67, 1252642226384594, ok67, allN_ex cut67 i (by omega) h67⟩
  rcases Nat.lt_or_ge i 69 with h68 | h68
  · exact ⟨Gbef8b590.p, 1921847, Gbef8b590.H, Gbef8b590.b, d68, X68, V68, 1252526817188748, ok68, allN_ex cut68 i (by omega) h68⟩
  rcases Nat.lt_or_ge i 70 with h69 | h69
  · exact ⟨Gd5fca89d.p, 1984011, Gd5fca89d.H, Gd5fca89d.b, d69, X69, V69, 1262248592768684, ok69, allN_ex cut69 i (by omega) h69⟩
  rcases Nat.lt_or_ge i 71 with h70 | h70
  · exact ⟨Gb39bf4b2.p, 1999277, Gb39bf4b2.H, Gb39bf4b2.b, d70, X70, V70, 1261643743242354, ok70, allN_ex cut70 i (by omega) h70⟩
  rcases Nat.lt_or_ge i 72 with h71 | h71
  · exact ⟨G837db044.p, 2030320, G837db044.H, G837db044.b, d71, X71, V71, 1251467903671828, ok71, allN_ex cut71 i (by omega) h71⟩
  rcases Nat.lt_or_ge i 73 with h72 | h72
  · exact ⟨G6f2346f8.p, 2026382, G6f2346f8.H, G6f2346f8.b, d72, X72, V72, 1252771802187482, ok72, allN_ex cut72 i (by omega) h72⟩
  rcases Nat.lt_or_ge i 74 with h73 | h73
  · exact ⟨G339cd9cd.p, 2034247, G339cd9cd.H, G339cd9cd.b, d73, X73, V73, 1252713696540806, ok73, allN_ex cut73 i (by omega) h73⟩
  rcases Nat.lt_or_ge i 75 with h74 | h74
  · exact ⟨G4ba5bf43.p, 1994929, G4ba5bf43.H, G4ba5bf43.b, d74, X74, V74, 1254757178421694, ok74, allN_ex cut74 i (by omega) h74⟩
  rcases Nat.lt_or_ge i 76 with h75 | h75
  · exact ⟨G63ff1513.p, 2034245, G63ff1513.H, G63ff1513.b, d75, X75, V75, 1251738771002478, ok75, allN_ex cut75 i (by omega) h75⟩
  rcases Nat.lt_or_ge i 77 with h76 | h76
  · exact ⟨G2521506d.p, 2014587, G2521506d.H, G2521506d.b, d76, X76, V76, 1254003175249828, ok76, allN_ex cut76 i (by omega) h76⟩
  rcases Nat.lt_or_ge i 78 with h77 | h77
  · exact ⟨G2886e4d9.p, 2026378, G2886e4d9.H, G2886e4d9.b, d77, X77, V77, 1254447854940500, ok77, allN_ex cut77 i (by omega) h77⟩
  rcases Nat.lt_or_ge i 79 with h78 | h78
  · exact ⟨G50a6e14e.p, 2006726, G50a6e14e.H, G50a6e14e.b, d78, X78, V78, 1254228017314674, ok78, allN_ex cut78 i (by omega) h78⟩
  rcases Nat.lt_or_ge i 80 with h79 | h79
  · exact ⟨Ga077feb3.p, 2014592, Ga077feb3.H, Ga077feb3.b, d79, X79, V79, 1253043548460868, ok79, allN_ex cut79 i (by omega) h79⟩
  rcases Nat.lt_or_ge i 81 with h80 | h80
  · exact ⟨G38a83941.p, 1970129, G38a83941.H, G38a83941.b, d80, X80, V80, 1255403310080902, ok80, allN_ex cut80 i (by omega) h80⟩
  rcases Nat.lt_or_ge i 82 with h81 | h81
  · exact ⟨Gc290e0a1.p, 2026378, Gc290e0a1.H, Gc290e0a1.b, d81, X81, V81, 1254554200499932, ok81, allN_ex cut81 i (by omega) h81⟩
  rcases Nat.lt_or_ge i 83 with h82 | h82
  · exact ⟨Gebd65681.p, 2038180, Gebd65681.H, Gebd65681.b, d82, X82, V82, 1250859501386414, ok82, allN_ex cut82 i (by omega) h82⟩
  rcases Nat.lt_or_ge i 84 with h83 | h83
  · exact ⟨G41366467.p, 2014588, G41366467.H, G41366467.b, d83, X83, V83, 1252887619788346, ok83, allN_ex cut83 i (by omega) h83⟩
  rcases Nat.lt_or_ge i 85 with h84 | h84
  · exact ⟨Gbc408152.p, 2034243, Gbc408152.H, Gbc408152.b, d84, X84, V84, 1253341167818008, ok84, allN_ex cut84 i (by omega) h84⟩
  rcases Nat.lt_or_ge i 86 with h85 | h85
  · exact ⟨G2ee0def7.p, 2010655, G2ee0def7.H, G2ee0def7.b, d85, X85, V85, 1254385755739490, ok85, allN_ex cut85 i (by omega) h85⟩
  rcases Nat.lt_or_ge i 87 with h86 | h86
  · exact ⟨Gc04e3ee2.p, 2042109, Gc04e3ee2.H, Gc04e3ee2.b, d86, X86, V86, 1251300367713028, ok86, allN_ex cut86 i (by omega) h86⟩
  rcases Nat.lt_or_ge i 88 with h87 | h87
  · exact ⟨G9300dc50.p, 2041237, G9300dc50.H, G9300dc50.b, d87, X87, V87, 1268401227499948, ok87, allN_ex cut87 i (by omega) h87⟩
  rcases Nat.lt_or_ge i 89 with h88 | h88
  · exact ⟨G220890c5.p, 2034241, G220890c5.H, G220890c5.b, d88, X88, V88, 1253496931661026, ok88, allN_ex cut88 i (by omega) h88⟩
  rcases Nat.lt_or_ge i 90 with h89 | h89
  · exact ⟨G97b1b525.p, 2038177, G97b1b525.H, G97b1b525.b, d89, X89, V89, 1252022762191820, ok89, allN_ex cut89 i (by omega) h89⟩
  rcases Nat.lt_or_ge i 91 with h90 | h90
  · exact ⟨G7e78ee7b.p, 2026377, G7e78ee7b.H, G7e78ee7b.b, d90, X90, V90, 1253912219921042, ok90, allN_ex cut90 i (by omega) h90⟩
  rcases Nat.lt_or_ge i 92 with h91 | h91
  · exact ⟨G43635b12.p, 2043495, G43635b12.H, G43635b12.b, d91, X91, V91, 1265983633981552, ok91, allN_ex cut91 i (by omega) h91⟩
  rcases Nat.lt_or_ge i 93 with h92 | h92
  · exact ⟨G0142fce8.p, 2034245, G0142fce8.H, G0142fce8.b, d92, X92, V92, 1251600740393678, ok92, allN_ex cut92 i (by omega) h92⟩
  rcases Nat.lt_or_ge i 94 with h93 | h93
  · exact ⟨G58c99079.p, 2010657, G58c99079.H, G58c99079.b, d93, X93, V93, 1253453558277784, ok93, allN_ex cut93 i (by omega) h93⟩
  rcases Nat.lt_or_ge i 95 with h94 | h94
  · exact ⟨G7875f0bb.p, 2034246, G7875f0bb.H, G7875f0bb.b, d94, X94, V94, 1251637803834316, ok94, allN_ex cut94 i (by omega) h94⟩
  rcases Nat.lt_or_ge i 96 with h95 | h95
  · exact ⟨G26c1c79d.p, 2030475, G26c1c79d.H, G26c1c79d.b, d95, X95, V95, 1258946717133752, ok95, allN_ex cut95 i (by omega) h95⟩
  rcases Nat.lt_or_ge i 97 with h96 | h96
  · exact ⟨G76691ee0.p, 1926353, G76691ee0.H, G76691ee0.b, d96, X96, V96, 1251978344126212, ok96, allN_ex cut96 i (by omega) h96⟩
  rcases Nat.lt_or_ge i 98 with h97 | h97
  · exact ⟨Gec634b6d.p, 1956860, Gec634b6d.H, Gec634b6d.b, d97, X97, V97, 1252584693908852, ok97, allN_ex cut97 i (by omega) h97⟩
  rcases Nat.lt_or_ge i 99 with h98 | h98
  · exact ⟨Gbb626068.p, 2042110, Gbb626068.H, Gbb626068.b, d98, X98, V98, 1251743471239586, ok98, allN_ex cut98 i (by omega) h98⟩
  rcases Nat.lt_or_ge i 100 with h99 | h99
  · exact ⟨G684a55bd.p, 2034246, G684a55bd.H, G684a55bd.b, d99, X99, V99, 1251959290060524, ok99, allN_ex cut99 i (by omega) h99⟩
  rcases Nat.lt_or_ge i 101 with h100 | h100
  · exact ⟨G2d17cc50.p, 2024701, G2d17cc50.H, G2d17cc50.b, d100, X100, V100, 1259828233730076, ok100, allN_ex cut100 i (by omega) h100⟩
  rcases Nat.lt_or_ge i 102 with h101 | h101
  · exact ⟨G0f882906.p, 1998023, G0f882906.H, G0f882906.b, d101, X101, V101, 1256863284263716, ok101, allN_ex cut101 i (by omega) h101⟩
  rcases Nat.lt_or_ge i 103 with h102 | h102
  · exact ⟨Gbde302bf.p, 2038176, Gbde302bf.H, Gbde302bf.b, d102, X102, V102, 1251498441560314, ok102, allN_ex cut102 i (by omega) h102⟩
  rcases Nat.lt_or_ge i 104 with h103 | h103
  · exact ⟨Gddad4815.p, 2034243, Gddad4815.H, Gddad4815.b, d103, X103, V103, 1252665699743510, ok103, allN_ex cut103 i (by omega) h103⟩
  rcases Nat.lt_or_ge i 105 with h104 | h104
  · exact ⟨Gfc9d19f1.p, 2038176, Gfc9d19f1.H, Gfc9d19f1.b, d104, X104, V104, 1251982598390982, ok104, allN_ex cut104 i (by omega) h104⟩
  rcases Nat.lt_or_ge i 106 with h105 | h105
  · exact ⟨G930d5e9b.p, 1996756, G930d5e9b.H, G930d5e9b.b, d105, X105, V105, 1256735782210212, ok105, allN_ex cut105 i (by omega) h105⟩
  rcases Nat.lt_or_ge i 107 with h106 | h106
  · exact ⟨Gdc3fc070.p, 1947685, Gdc3fc070.H, Gdc3fc070.b, d106, X106, V106, 1252174689240282, ok106, allN_ex cut106 i (by omega) h106⟩
  rcases Nat.lt_or_ge i 108 with h107 | h107
  · exact ⟨G40ee2c3f.p, 2042109, G40ee2c3f.H, G40ee2c3f.b, d107, X107, V107, 1252115797352570, ok107, allN_ex cut107 i (by omega) h107⟩
  rcases Nat.lt_or_ge i 109 with h108 | h108
  · exact ⟨Gb6c6bac7.p, 2042106, Gb6c6bac7.H, Gb6c6bac7.b, d108, X108, V108, 1252655666045794, ok108, allN_ex cut108 i (by omega) h108⟩
  rcases Nat.lt_or_ge i 110 with h109 | h109
  · exact ⟨G62a3b55c.p, 2042106, G62a3b55c.H, G62a3b55c.b, d109, X109, V109, 1252925110171892, ok109, allN_ex cut109 i (by omega) h109⟩
  rcases Nat.lt_or_ge i 111 with h110 | h110
  · exact ⟨G4eef657a.p, 2034247, G4eef657a.H, G4eef657a.b, d110, X110, V110, 1252703929873406, ok110, allN_ex cut110 i (by omega) h110⟩
  rcases Nat.lt_or_ge i 112 with h111 | h111
  · exact ⟨G7ed99819.p, 2042104, G7ed99819.H, G7ed99819.b, d111, X111, V111, 1253084554919536, ok111, allN_ex cut111 i (by omega) h111⟩
  rcases Nat.lt_or_ge i 113 with h112 | h112
  · exact ⟨G097b9c3b.p, 2042105, G097b9c3b.H, G097b9c3b.b, d112, X112, V112, 1252467866782464, ok112, allN_ex cut112 i (by omega) h112⟩
  rcases Nat.lt_or_ge i 114 with h113 | h113
  · exact ⟨G9f0487e9.p, 1922650, G9f0487e9.H, G9f0487e9.b, d113, X113, V113, 1253450563777632, ok113, allN_ex cut113 i (by omega) h113⟩
  rcases Nat.lt_or_ge i 115 with h114 | h114
  · exact ⟨G8f79e458.p, 2034246, G8f79e458.H, G8f79e458.b, d114, X114, V114, 1252591477480710, ok114, allN_ex cut114 i (by omega) h114⟩
  rcases Nat.lt_or_ge i 116 with h115 | h115
  · exact ⟨Gaf5e1bf1.p, 2034245, Gaf5e1bf1.H, Gaf5e1bf1.b, d115, X115, V115, 1252513240970680, ok115, allN_ex cut115 i (by omega) h115⟩
  rcases Nat.lt_or_ge i 117 with h116 | h116
  · exact ⟨Gbe5144b3.p, 1932567, Gbe5144b3.H, Gbe5144b3.b, d116, X116, V116, 1253504533700758, ok116, allN_ex cut116 i (by omega) h116⟩
  rcases Nat.lt_or_ge i 118 with h117 | h117
  · exact ⟨G29fffd84.p, 2034244, G29fffd84.H, G29fffd84.b, d117, X117, V117, 1252542903551348, ok117, allN_ex cut117 i (by omega) h117⟩
  rcases Nat.lt_or_ge i 119 with h118 | h118
  · exact ⟨G070d909b.p, 2072361, G070d909b.H, G070d909b.b, d118, X118, V118, 1270051414001156, ok118, allN_ex cut118 i (by omega) h118⟩
  rcases Nat.lt_or_ge i 120 with h119 | h119
  · exact ⟨G4d6a4684.p, 2049972, G4d6a4684.H, G4d6a4684.b, d119, X119, V119, 1252361158266004, ok119, allN_ex cut119 i (by omega) h119⟩
  rcases Nat.lt_or_ge i 121 with h120 | h120
  · exact ⟨G286e1328.p, 2042106, G286e1328.H, G286e1328.b, d120, X120, V120, 1252555177642156, ok120, allN_ex cut120 i (by omega) h120⟩
  rcases Nat.lt_or_ge i 122 with h121 | h121
  · exact ⟨Gec91220c.p, 2034245, Gec91220c.H, Gec91220c.b, d121, X121, V121, 1253062890791316, ok121, allN_ex cut121 i (by omega) h121⟩
  rcases Nat.lt_or_ge i 123 with h122 | h122
  · exact ⟨Ga275b05c.p, 2073673, Ga275b05c.H, Ga275b05c.b, d122, X122, V122, 1270625007896240, ok122, allN_ex cut122 i (by omega) h122⟩
  rcases Nat.lt_or_ge i 124 with h123 | h123
  · exact ⟨G7c0f2485.p, 2042106, G7c0f2485.H, G7c0f2485.b, d123, X123, V123, 1251443656877634, ok123, allN_ex cut123 i (by omega) h123⟩
  rcases Nat.lt_or_ge i 125 with h124 | h124
  · exact ⟨G470d98bf.p, 2042109, G470d98bf.H, G470d98bf.b, d124, X124, V124, 1252805238041388, ok124, allN_ex cut124 i (by omega) h124⟩
  rcases Nat.lt_or_ge i 126 with h125 | h125
  · exact ⟨G18fed4ce.p, 2034246, G18fed4ce.H, G18fed4ce.b, d125, X125, V125, 1253055146694900, ok125, allN_ex cut125 i (by omega) h125⟩
  rcases Nat.lt_or_ge i 127 with h126 | h126
  · exact ⟨G842b38df.p, 2034245, G842b38df.H, G842b38df.b, d126, X126, V126, 1252160520336456, ok126, allN_ex cut126 i (by omega) h126⟩
  rcases Nat.lt_or_ge i 128 with h127 | h127
  · exact ⟨G80f50da2.p, 2053064, G80f50da2.H, G80f50da2.b, d127, X127, V127, 1269250598067868, ok127, allN_ex cut127 i (by omega) h127⟩
  rcases Nat.lt_or_ge i 129 with h128 | h128
  · exact ⟨G4edd4976.p, 2046641, G4edd4976.H, G4edd4976.b, d128, X128, V128, 1269566315891772, ok128, allN_ex cut128 i (by omega) h128⟩
  omega
/-- the long edges of a minimizer with the hull `row211` -/
theorem list (h07 : Known) : RowList T28.One.R211.adj es K := row_list h07 (T := T) rd rfl rfl rfl cuts auts ht
end T28.HC1.PR211
#print axioms T28.HC1.PR211.list
