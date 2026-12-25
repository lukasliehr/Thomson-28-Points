import T28.HullCertPR226S0
import T28.HullCertPR226S1
import T28.HullCertPR226S2
import T28.HullCertPR226S3
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T28.HC1.PR226
open T28.HC1 T28.Face T28.Face.K

theorem cuts : ∀ i < 42, RowCut F E W (T.D i) := by
  intro i hi
  rcases Nat.lt_or_ge i 1 with h0 | h0
  · exact ⟨G3200789f.p, 1979505, G3200789f.H, G3200789f.b, d0, X0, V0, 1252953830143326, ok0, allN_ex cut0 i (by omega) h0⟩
  rcases Nat.lt_or_ge i 2 with h1 | h1
  · exact ⟨G27e7fc36.p, 1975842, G27e7fc36.H, G27e7fc36.b, d1, X1, V1, 1250951032364792, ok1, allN_ex cut1 i (by omega) h1⟩
  rcases Nat.lt_or_ge i 3 with h2 | h2
  · exact ⟨G8e435266.p, 1976573, G8e435266.H, G8e435266.b, d2, X2, V2, 1250532932792328, ok2, allN_ex cut2 i (by omega) h2⟩
  rcases Nat.lt_or_ge i 4 with h3 | h3
  · exact ⟨Gac8a98d2.p, 2015031, Gac8a98d2.H, Gac8a98d2.b, d3, X3, V3, 1255467747636798, ok3, allN_ex cut3 i (by omega) h3⟩
  rcases Nat.lt_or_ge i 5 with h4 | h4
  · exact ⟨G4907bdb8.p, 2024163, G4907bdb8.H, G4907bdb8.b, d4, X4, V4, 1256776380950310, ok4, allN_ex cut4 i (by omega) h4⟩
  rcases Nat.lt_or_ge i 6 with h5 | h5
  · exact ⟨G62db604a.p, 2009549, G62db604a.H, G62db604a.b, d5, X5, V5, 1251157757553952, ok5, allN_ex cut5 i (by omega) h5⟩
  rcases Nat.lt_or_ge i 7 with h6 | h6
  · exact ⟨Gaf790c77.p, 2010226, Gaf790c77.H, Gaf790c77.b, d6, X6, V6, 1253217097461402, ok6, allN_ex cut6 i (by omega) h6⟩
  rcases Nat.lt_or_ge i 8 with h7 | h7
  · exact ⟨Gcf11a884.p, 1991871, Gcf11a884.H, Gcf11a884.b, d7, X7, V7, 1256615559310898, ok7, allN_ex cut7 i (by omega) h7⟩
  rcases Nat.lt_or_ge i 9 with h8 | h8
  · exact ⟨G93096d13.p, 2037534, G93096d13.H, G93096d13.b, d8, X8, V8, 1257188451630520, ok8, allN_ex cut8 i (by omega) h8⟩
  rcases Nat.lt_or_ge i 10 with h9 | h9
  · exact ⟨G880cc335.p, 2018233, G880cc335.H, G880cc335.b, d9, X9, V9, 1251990430698710, ok9, allN_ex cut9 i (by omega) h9⟩
  rcases Nat.lt_or_ge i 11 with h10 | h10
  · exact ⟨Gad4e6011.p, 2076094, Gad4e6011.H, Gad4e6011.b, d10, X10, V10, 1264446108525232, ok10, allN_ex cut10 i (by omega) h10⟩
  rcases Nat.lt_or_ge i 12 with h11 | h11
  · exact ⟨G3a5a5956.p, 2070434, G3a5a5956.H, G3a5a5956.b, d11, X11, V11, 1262946499289450, ok11, allN_ex cut11 i (by omega) h11⟩
  rcases Nat.lt_or_ge i 13 with h12 | h12
  · exact ⟨Gf122bd39.p, 2016181, Gf122bd39.H, Gf122bd39.b, d12, X12, V12, 1256078292942504, ok12, allN_ex cut12 i (by omega) h12⟩
  rcases Nat.lt_or_ge i 14 with h13 | h13
  · exact ⟨G1742e849.p, 2010113, G1742e849.H, G1742e849.b, d13, X13, V13, 1257090014790858, ok13, allN_ex cut13 i (by omega) h13⟩
  rcases Nat.lt_or_ge i 15 with h14 | h14
  · exact ⟨G07c2c7b6.p, 1986648, G07c2c7b6.H, G07c2c7b6.b, d14, X14, V14, 1257161212491404, ok14, allN_ex cut14 i (by omega) h14⟩
  rcases Nat.lt_or_ge i 16 with h15 | h15
  · exact ⟨Gf5925355.p, 2029544, Gf5925355.H, Gf5925355.b, d15, X15, V15, 1260997681628968, ok15, allN_ex cut15 i (by omega) h15⟩
  rcases Nat.lt_or_ge i 17 with h16 | h16
  · exact ⟨Gefef5e82.p, 2015240, Gefef5e82.H, Gefef5e82.b, d16, X16, V16, 1249925587451782, ok16, allN_ex cut16 i (by omega) h16⟩
  rcases Nat.lt_or_ge i 18 with h17 | h17
  · exact ⟨G30afa511.p, 2037793, G30afa511.H, G30afa511.b, d17, X17, V17, 1262568248391208, ok17, allN_ex cut17 i (by omega) h17⟩
  rcases Nat.lt_or_ge i 19 with h18 | h18
  · exact ⟨G92085f31.p, 2033003, G92085f31.H, G92085f31.b, d18, X18, V18, 1260335242321536, ok18, allN_ex cut18 i (by omega) h18⟩
  rcases Nat.lt_or_ge i 20 with h19 | h19
  · exact ⟨Gdea470d6.p, 2021207, Gdea470d6.H, Gdea470d6.b, d19, X19, V19, 1260756598462140, ok19, allN_ex cut19 i (by omega) h19⟩
  rcases Nat.lt_or_ge i 21 with h20 | h20
  · exact ⟨G5a09eb04.p, 2016516, G5a09eb04.H, G5a09eb04.b, d20, X20, V20, 1252586469669832, ok20, allN_ex cut20 i (by omega) h20⟩
  rcases Nat.lt_or_ge i 22 with h21 | h21
  · exact ⟨G682385cb.p, 2006304, G682385cb.H, G682385cb.b, d21, X21, V21, 1251157981635726, ok21, allN_ex cut21 i (by omega) h21⟩
  rcases Nat.lt_or_ge i 23 with h22 | h22
  · exact ⟨Gab0a2eef.p, 2036781, Gab0a2eef.H, Gab0a2eef.b, d22, X22, V22, 1263218786241296, ok22, allN_ex cut22 i (by omega) h22⟩
  rcases Nat.lt_or_ge i 24 with h23 | h23
  · exact ⟨Gfea9e411.p, 2015050, Gfea9e411.H, Gfea9e411.b, d23, X23, V23, 1250851468995796, ok23, allN_ex cut23 i (by omega) h23⟩
  rcases Nat.lt_or_ge i 25 with h24 | h24
  · exact ⟨G1e82dde4.p, 1973187, G1e82dde4.H, G1e82dde4.b, d24, X24, V24, 1256887302344908, ok24, allN_ex cut24 i (by omega) h24⟩
  rcases Nat.lt_or_ge i 26 with h25 | h25
  · exact ⟨Ga1111d7e.p, 2026381, Ga1111d7e.H, Ga1111d7e.b, d25, X25, V25, 1250698436658170, ok25, allN_ex cut25 i (by omega) h25⟩
  rcases Nat.lt_or_ge i 27 with h26 | h26
  · exact ⟨G65faa172.p, 2052938, G65faa172.H, G65faa172.b, d26, X26, V26, 1251209779565924, ok26, allN_ex cut26 i (by omega) h26⟩
  rcases Nat.lt_or_ge i 28 with h27 | h27
  · exact ⟨G372af67d.p, 2007363, G372af67d.H, G372af67d.b, d27, X27, V27, 1249928080908328, ok27, allN_ex cut27 i (by omega) h27⟩
  rcases Nat.lt_or_ge i 29 with h28 | h28
  · exact ⟨Gf9e21569.p, 1945809, Gf9e21569.H, Gf9e21569.b, d28, X28, V28, 1252028851241780, ok28, allN_ex cut28 i (by omega) h28⟩
  rcases Nat.lt_or_ge i 30 with h29 | h29
  · exact ⟨G3e5a1dbb.p, 1947374, G3e5a1dbb.H, G3e5a1dbb.b, d29, X29, V29, 1251862038056598, ok29, allN_ex cut29 i (by omega) h29⟩
  rcases Nat.lt_or_ge i 31 with h30 | h30
  · exact ⟨G8d964941.p, 2030319, G8d964941.H, G8d964941.b, d30, X30, V30, 1250470826288106, ok30, allN_ex cut30 i (by omega) h30⟩
  rcases Nat.lt_or_ge i 32 with h31 | h31
  · exact ⟨G03c1dcf3.p, 1920074, G03c1dcf3.H, G03c1dcf3.b, d31, X31, V31, 1249659377403664, ok31, allN_ex cut31 i (by omega) h31⟩
  rcases Nat.lt_or_ge i 33 with h32 | h32
  · exact ⟨Gc40d170b.p, 1908280, Gc40d170b.H, Gc40d170b.b, d32, X32, V32, 1250146517283212, ok32, allN_ex cut32 i (by omega) h32⟩
  rcases Nat.lt_or_ge i 34 with h33 | h33
  · exact ⟨Gdc24ffbd.p, 2073549, Gdc24ffbd.H, Gdc24ffbd.b, d33, X33, V33, 1269159644318478, ok33, allN_ex cut33 i (by omega) h33⟩
  rcases Nat.lt_or_ge i 35 with h34 | h34
  · exact ⟨Ga5549b38.p, 2016961, Ga5549b38.H, Ga5549b38.b, d34, X34, V34, 1251849479003336, ok34, allN_ex cut34 i (by omega) h34⟩
  rcases Nat.lt_or_ge i 36 with h35 | h35
  · exact ⟨Gf4e6d954.p, 1993541, Gf4e6d954.H, Gf4e6d954.b, d35, X35, V35, 1259629958251780, ok35, allN_ex cut35 i (by omega) h35⟩
  rcases Nat.lt_or_ge i 37 with h36 | h36
  · exact ⟨G27ca3407.p, 2082142, G27ca3407.H, G27ca3407.b, d36, X36, V36, 1270753152804208, ok36, allN_ex cut36 i (by omega) h36⟩
  rcases Nat.lt_or_ge i 38 with h37 | h37
  · exact ⟨G23774fd6.p, 2023376, G23774fd6.H, G23774fd6.b, d37, X37, V37, 1254963468623560, ok37, allN_ex cut37 i (by omega) h37⟩
  rcases Nat.lt_or_ge i 39 with h38 | h38
  · exact ⟨Gb50c2038.p, 2026076, Gb50c2038.H, Gb50c2038.b, d38, X38, V38, 1254970226594766, ok38, allN_ex cut38 i (by omega) h38⟩
  rcases Nat.lt_or_ge i 40 with h39 | h39
  · exact ⟨G09f8008a.p, 1945293, G09f8008a.H, G09f8008a.b, d39, X39, V39, 1249256599051436, ok39, allN_ex cut39 i (by omega) h39⟩
  rcases Nat.lt_or_ge i 41 with h40 | h40
  · exact ⟨Gd59832fd.p, 1952939, Gd59832fd.H, Gd59832fd.b, d40, X40, V40, 1251804577359500, ok40, allN_ex cut40 i (by omega) h40⟩
  rcases Nat.lt_or_ge i 42 with h41 | h41
  · exact ⟨G435c69c2.p, 1944372, G435c69c2.H, G435c69c2.b, d41, X41, V41, 1251847228533814, ok41, allN_ex cut41 i (by omega) h41⟩
  omega
/-- the long edges of a minimizer with the hull `row226` -/
theorem list (h07 : Known) : RowList Ref.refRow es K := row_list h07 (T := T) rd rfl rfl rfl cuts auts ht
end T28.HC1.PR226
#print axioms T28.HC1.PR226.list
