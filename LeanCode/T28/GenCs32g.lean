import T28.GenWLong
import T28.GenCs32gA0
import T28.GenCs32gA1
import T28.GenCs32gA2
import T28.GenCs32gA3
import T28.GenCs32gA4

/-! # Class s32g: the hull of a minimizer is excluded by the test with nine labels, or it is a hull of the list, or its mirror image (written by work/genw/mkw.py) -/

set_option maxRecDepth 100000
set_option Elab.async false
namespace T28.Gen.Cs32g
open Hull27 Finset

noncomputable def Q0 : List (List ℕ) := [R0, R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12, R13, R14, R15, R16, R17, R18, R19, R20, R21, R22, R23, R24, R25, R26, R27, R28, R29, R30, R31, R32, R33, R34, R35, R36, R37, R38, R39, R40, R41, R42, R43, R44, R45, R46, R47, R48, R49]
theorem q0 : GenW.Shuts W J N Q0 := .cons c0 (.cons c1 (.cons c2 (.cons c3 (.cons c4 (.cons c5 (.cons c6 (.cons c7 (.cons c8 (.cons c9 (.cons c10 (.cons c11 (.cons c12 (.cons c13 (.cons c14 (.cons c15 (.cons c16 (.cons c17 (.cons c18 (.cons c19 (.cons c20 (.cons c21 (.cons c22 (.cons c23 (.cons c24 (.cons c25 (.cons c26 (.cons c27 (.cons c28 (.cons c29 (.cons c30 (.cons c31 (.cons c32 (.cons c33 (.cons c34 (.cons c35 (.cons c36 (.cons c37 (.cons c38 (.cons c39 (.cons c40 (.cons c41 (.cons c42 (.cons c43 (.cons c44 (.cons c45 (.cons c46 (.cons c47 (.cons c48 (.cons c49 (.nil))))))))))))))))))))))))))))))))))))))))))))))))))
noncomputable def Q1 : List (List ℕ) := [R50, R51, R52, R53, R54, R55, R56, R57, R58, R59, R60, R61, R62, R63, R64, R65, R66, R67, R68, R69, R70, R71, R72, R73, R74, R75, R76, R77, R78, R79, R80, R81, R82, R83, R84, R85, R86, R87, R88, R89, R90, R91, R92, R93, R94, R95, R96, R97, R98, R99]
theorem q1 : GenW.Shuts W J N Q1 := .cons c50 (.cons c51 (.cons c52 (.cons c53 (.cons c54 (.cons c55 (.cons c56 (.cons c57 (.cons c58 (.cons c59 (.cons c60 (.cons c61 (.cons c62 (.cons c63 (.cons c64 (.cons c65 (.cons c66 (.cons c67 (.cons c68 (.cons c69 (.cons c70 (.cons c71 (.cons c72 (.cons c73 (.cons c74 (.cons c75 (.cons c76 (.cons c77 (.cons c78 (.cons c79 (.cons c80 (.cons c81 (.cons c82 (.cons c83 (.cons c84 (.cons c85 (.cons c86 (.cons c87 (.cons c88 (.cons c89 (.cons c90 (.cons c91 (.cons c92 (.cons c93 (.cons c94 (.cons c95 (.cons c96 (.cons c97 (.cons c98 (.cons c99 (.nil))))))))))))))))))))))))))))))))))))))))))))))))))
noncomputable def Q2 : List (List ℕ) := [R100, R101, R102, R103, R104, R105, R106, R107, R108, R109, R110, R111, R112, R113, R114, R115, R116, R117, R118, R119, R120, R121, R122, R123, R124, R125, R126, R127, R128, R129, R130, R131, R132, R133, R134, R135, R136, R137, R138, R139, R140, R141, R142, R143, R144, R145, R146, R147, R148, R149]
theorem q2 : GenW.Shuts W J N Q2 := .cons c100 (.cons c101 (.cons c102 (.cons c103 (.cons c104 (.cons c105 (.cons c106 (.cons c107 (.cons c108 (.cons c109 (.cons c110 (.cons c111 (.cons c112 (.cons c113 (.cons c114 (.cons c115 (.cons c116 (.cons c117 (.cons c118 (.cons c119 (.cons c120 (.cons c121 (.cons c122 (.cons c123 (.cons c124 (.cons c125 (.cons c126 (.cons c127 (.cons c128 (.cons c129 (.cons c130 (.cons c131 (.cons c132 (.cons c133 (.cons c134 (.cons c135 (.cons c136 (.cons c137 (.cons c138 (.cons c139 (.cons c140 (.cons c141 (.cons c142 (.cons c143 (.cons c144 (.cons c145 (.cons c146 (.cons c147 (.cons c148 (.cons c149 (.nil))))))))))))))))))))))))))))))))))))))))))))))))))
noncomputable def Q3 : List (List ℕ) := [R150, R151, R152, R153, R154, R155, R156, R157, R158, R159, R160, R161, R162, R163, R164, R165, R166, R167, R168, R169, R170, R171, R172, R173, R174, R175, R176, R177, R178, R179, R180, R181, R182, R183, R184, R185, R186, R187, R188, R189, R190, R191, R192, R193, R194, R195, R196, R197]
theorem q3 : GenW.Shuts W J N Q3 := .cons c150 (.cons c151 (.cons c152 (.cons c153 (.cons c154 (.cons c155 (.cons c156 (.cons c157 (.cons c158 (.cons c159 (.cons c160 (.cons c161 (.cons c162 (.cons c163 (.cons c164 (.cons c165 (.cons c166 (.cons c167 (.cons c168 (.cons c169 (.cons c170 (.cons c171 (.cons c172 (.cons c173 (.cons c174 (.cons c175 (.cons c176 (.cons c177 (.cons c178 (.cons c179 (.cons c180 (.cons c181 (.cons c182 (.cons c183 (.cons c184 (.cons c185 (.cons c186 (.cons c187 (.cons c188 (.cons c189 (.cons c190 (.cons c191 (.cons c192 (.cons c193 (.cons c194 (.cons c195 (.cons c196 (.cons c197 (.nil))))))))))))))))))))))))))))))))))))))))))))))))
theorem short : GenW.SearchV D J C0 N :=
  GenW.roots_ok (X := C0) (Y := C1) (Z := C2) (R := Q0 ++ (Q1 ++ (Q2 ++ (Q3)))) tab der7 (List.mem_cons_self) (List.mem_cons_self)
    (q0.append (q1.append (q2.append q3))) (by decide +kernel) (by decide)
theorem search : GenW.SearchV D (orJ (sumJ D) (orJ (nineJ T28.HC9.test) (hullJ HH nH))) C0 N := short.long

end T28.Gen.Cs32g
#print axioms T28.Gen.Cs32g.search
