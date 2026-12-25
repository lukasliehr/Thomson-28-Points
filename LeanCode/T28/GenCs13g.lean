import T28.GenWLong
import T28.GenCs13gA0
import T28.GenCs13gA1
import T28.GenCs13gA2
import T28.GenCs13gA3
import T28.GenCs13gA4
import T28.GenCs13gA5
import T28.GenCs13gA6

/-! # Class s13g: the hull of a minimizer is excluded by the test with nine labels, or it is a hull of the list, or its mirror image (written by work/genw/mkw.py) -/

set_option maxRecDepth 100000
set_option Elab.async false
namespace T28.Gen.Cs13g
open Hull27 Finset

noncomputable def Q0 : List (List ℕ) := [R0, R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12, R13, R14, R15, R16, R17, R18, R19, R20, R21, R22, R23, R24, R25, R26, R27, R28, R29, R30, R31, R32, R33, R34, R35, R36, R37, R38, R39, R40, R41, R42, R43, R44, R45, R46, R47, R48, R49]
theorem q0 : GenW.Shuts W J N Q0 := .cons c0 (.cons c1 (.cons c2 (.cons c3 (.cons c4 (.cons c5 (.cons c6 (.cons c7 (.cons c8 (.cons c9 (.cons c10 (.cons c11 (.cons c12 (.cons c13 (.cons c14 (.cons c15 (.cons c16 (.cons c17 (.cons c18 (.cons c19 (.cons c20 (.cons c21 (.cons c22 (.cons c23 (.cons c24 (.cons c25 (.cons c26 (.cons c27 (.cons c28 (.cons c29 (.cons c30 (.cons c31 (.cons c32 (.cons c33 (.cons c34 (.cons c35 (.cons c36 (.cons c37 (.cons c38 (.cons c39 (.cons c40 (.cons c41 (.cons c42 (.cons c43 (.cons c44 (.cons c45 (.cons c46 (.cons c47 (.cons c48 (.cons c49 (.nil))))))))))))))))))))))))))))))))))))))))))))))))))
noncomputable def Q1 : List (List ℕ) := [R50, R51, R52, R53, R54, R55, R56, R57, R58, R59, R60, R61, R62, R63, R64, R65, R66, R67, R68, R69, R70, R71, R72, R73, R74, R75, R76, R77, R78, R79, R80, R81, R82, R83, R84, R85, R86, R87, R88, R89, R90, R91, R92, R93, R94, R95, R96]
theorem q1 : GenW.Shuts W J N Q1 := .cons c50 (.cons c51 (.cons c52 (.cons c53 (.cons c54 (.cons c55 (.cons c56 (.cons c57 (.cons c58 (.cons c59 (.cons c60 (.cons c61 (.cons c62 (.cons c63 (.cons c64 (.cons c65 (.cons c66 (.cons c67 (.cons c68 (.cons c69 (.cons c70 (.cons c71 (.cons c72 (.cons c73 (.cons c74 (.cons c75 (.cons c76 (.cons c77 (.cons c78 (.cons c79 (.cons c80 (.cons c81 (.cons c82 (.cons c83 (.cons c84 (.cons c85 (.cons c86 (.cons c87 (.cons c88 (.cons c89 (.cons c90 (.cons c91 (.cons c92 (.cons c93 (.cons c94 (.cons c95 (.cons c96 (.nil)))))))))))))))))))))))))))))))))))))))))))))))
theorem short : GenW.SearchV D J C0 N :=
  GenW.roots_ok (X := C0) (Y := C1) (Z := C2) (R := Q0 ++ (Q1)) tab der7 (List.mem_cons_self) (List.mem_cons_self)
    (q0.append q1) (by decide +kernel) (by decide)
theorem search : GenW.SearchV D (orJ (sumJ D) (orJ (nineJ T28.HC9.test) (hullJ HH nH))) C0 N := short.long

end T28.Gen.Cs13g
#print axioms T28.Gen.Cs13g.search
