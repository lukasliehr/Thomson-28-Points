import T28.GenRoot
import T28.GenUnit
import T28.GenZero
import T28.GenNone9
import T28.GenC30U0
import T28.GenC30U1
import T28.GenC30U2
import T28.GenC30U3
import T28.GenC30U4
import T28.GenC30U5
import T28.GenC30U6
import T28.GenC30U7
import T28.GenC30U8
import T28.GenC30U9
import T28.GenC30U10
import T28.GenC30U11
import T28.GenC30U12
import T28.GenC30U13
import T28.GenC30U14
import T28.GenC30U15
import T28.GenC30U16
import T28.GenC30U17
import T28.GenC30U18
import T28.GenC30U19
import T28.GenC30U20
import T28.GenC30U21
import T28.GenC30U22
import T28.GenC30U23
import T28.GenC30U24
import T28.GenC30U25
import T28.GenC30U26
import T28.GenC30U27
import T28.GenC30U28
import T28.GenC30U29
import T28.GenC30U30
import T28.GenC30U31
import T28.GenC30U32
import T28.GenC30U33
import T28.GenC30U34
import T28.GenC30U35
import T28.GenC30U36
import T28.GenC30U37
import T28.GenC30U38
import T28.GenC30U39
import T28.GenC30U40
import T28.GenC30U41
import T28.GenC30U42
import T28.GenC30U43
import T28.GenC30U44
import T28.GenC30U45

/-! # Class 30: the hull of a minimizer is excluded by the test with nine labels, or it is a hull of the list, or its mirror image -/

set_option maxRecDepth 100000
set_option Elab.async false
namespace T28.Gen.C30
open Hull27 Finset

theorem good : goodHulls HH nH 0 = true := by decide +kernel
theorem h28 : ∀ k, cn N k ≤ 28 := by
  intro k; unfold cn N; rcases k - 4 with _ | _ | _ | _ | _ <;> simp
theorem e0 : encB w0_253 (stV R0 (cn N)) = true := by decide +kernel
theorem a0_0 : Closes C0 J w0_0 b0_0 h0_0 := unit_shut u0_0 trivial
theorem a0_1 : Closes C0 J w0_1 b0_1 h0_1 := unit_shut u0_1 ⟨a0_0, trivial⟩
theorem a0_2 : Closes C0 J w0_2 b0_2 h0_2 := unit_shut u0_2 trivial
theorem a0_3 : Closes C0 J w0_3 b0_3 h0_3 := unit_shut u0_3 ⟨a0_2, trivial⟩
theorem a0_4 : Closes C0 J w0_4 b0_4 h0_4 := unit_shut u0_4 trivial
theorem a0_5 : Closes C0 J w0_5 b0_5 h0_5 := unit_shut u0_5 trivial
theorem a0_6 : Closes C0 J w0_6 b0_6 h0_6 := unit_shut u0_6 trivial
theorem a0_7 : Closes C0 J w0_7 b0_7 h0_7 := unit_shut u0_7 ⟨a0_4, a0_5, a0_6, trivial⟩
theorem a0_8 : Closes C0 J w0_8 b0_8 h0_8 := unit_shut u0_8 trivial
theorem a0_9 : Closes C0 J w0_9 b0_9 h0_9 := unit_shut u0_9 trivial
theorem a0_10 : Closes C0 J w0_10 b0_10 h0_10 := unit_shut u0_10 ⟨a0_9, trivial⟩
theorem a0_11 : Closes C0 J w0_11 b0_11 h0_11 := unit_shut u0_11 trivial
theorem a0_12 : Closes C0 J w0_12 b0_12 h0_12 := unit_shut u0_12 trivial
theorem a0_13 : Closes C0 J w0_13 b0_13 h0_13 := unit_shut u0_13 ⟨a0_12, trivial⟩
theorem a0_14 : Closes C0 J w0_14 b0_14 h0_14 := unit_shut u0_14 ⟨a0_10, a0_11, a0_13, trivial⟩
theorem a0_15 : Closes C0 J w0_15 b0_15 h0_15 := unit_shut u0_15 ⟨a0_1, a0_3, a0_7, a0_8, a0_14, trivial⟩
theorem a0_16 : Closes C0 J w0_16 b0_16 h0_16 := unit_shut u0_16 trivial
theorem a0_17 : Closes C0 J w0_17 b0_17 h0_17 := unit_shut u0_17 ⟨a0_16, trivial⟩
theorem a0_18 : Closes C0 J w0_18 b0_18 h0_18 := unit_shut u0_18 ⟨a0_17, trivial⟩
theorem a0_19 : Closes C0 J w0_19 b0_19 h0_19 := unit_shut u0_19 trivial
theorem a0_20 : Closes C0 J w0_20 b0_20 h0_20 := unit_shut u0_20 ⟨a0_19, trivial⟩
theorem a0_21 : Closes C0 J w0_21 b0_21 h0_21 := unit_shut u0_21 ⟨a0_20, trivial⟩
theorem a0_22 : Closes C0 J w0_22 b0_22 h0_22 := unit_shut u0_22 ⟨a0_15, a0_18, a0_21, trivial⟩
theorem a0_23 : Closes C0 J w0_23 b0_23 h0_23 := unit_shut u0_23 trivial
theorem a0_24 : Closes C0 J w0_24 b0_24 h0_24 := unit_shut u0_24 ⟨a0_23, trivial⟩
theorem a0_25 : Closes C0 J w0_25 b0_25 h0_25 := unit_shut u0_25 trivial
theorem a0_26 : Closes C0 J w0_26 b0_26 h0_26 := unit_shut u0_26 ⟨a0_25, trivial⟩
theorem a0_27 : Closes C0 J w0_27 b0_27 h0_27 := unit_shut u0_27 trivial
theorem a0_28 : Closes C0 J w0_28 b0_28 h0_28 := unit_shut u0_28 trivial
theorem a0_29 : Closes C0 J w0_29 b0_29 h0_29 := unit_shut u0_29 trivial
theorem a0_30 : Closes C0 J w0_30 b0_30 h0_30 := unit_shut u0_30 ⟨a0_28, a0_29, trivial⟩
theorem a0_31 : Closes C0 J w0_31 b0_31 h0_31 := unit_shut u0_31 trivial
theorem a0_32 : Closes C0 J w0_32 b0_32 h0_32 := unit_shut u0_32 trivial
theorem a0_33 : Closes C0 J w0_33 b0_33 h0_33 := unit_shut u0_33 trivial
theorem a0_34 : Closes C0 J w0_34 b0_34 h0_34 := unit_shut u0_34 ⟨a0_31, a0_32, a0_33, trivial⟩
theorem a0_35 : Closes C0 J w0_35 b0_35 h0_35 := unit_shut u0_35 trivial
theorem a0_36 : Closes C0 J w0_36 b0_36 h0_36 := unit_shut u0_36 trivial
theorem a0_37 : Closes C0 J w0_37 b0_37 h0_37 := unit_shut u0_37 ⟨a0_24, a0_26, a0_27, a0_30, a0_34, a0_35, a0_36, trivial⟩
theorem a0_38 : Closes C0 J w0_38 b0_38 h0_38 := unit_shut u0_38 trivial
theorem a0_39 : Closes C0 J w0_39 b0_39 h0_39 := unit_shut u0_39 trivial
theorem a0_40 : Closes C0 J w0_40 b0_40 h0_40 := unit_shut u0_40 trivial
theorem a0_41 : Closes C0 J w0_41 b0_41 h0_41 := unit_shut u0_41 ⟨a0_38, a0_39, a0_40, trivial⟩
theorem a0_42 : Closes C0 J w0_42 b0_42 h0_42 := unit_shut u0_42 trivial
theorem a0_43 : Closes C0 J w0_43 b0_43 h0_43 := unit_shut u0_43 ⟨a0_42, trivial⟩
theorem a0_44 : Closes C0 J w0_44 b0_44 h0_44 := unit_shut u0_44 trivial
theorem a0_45 : Closes C0 J w0_45 b0_45 h0_45 := unit_shut u0_45 ⟨a0_44, trivial⟩
theorem a0_46 : Closes C0 J w0_46 b0_46 h0_46 := unit_shut u0_46 trivial
theorem a0_47 : Closes C0 J w0_47 b0_47 h0_47 := unit_shut u0_47 ⟨a0_41, a0_43, a0_45, a0_46, trivial⟩
theorem a0_48 : Closes C0 J w0_48 b0_48 h0_48 := unit_shut u0_48 trivial
theorem a0_49 : Closes C0 J w0_49 b0_49 h0_49 := unit_shut u0_49 trivial
theorem a0_50 : Closes C0 J w0_50 b0_50 h0_50 := unit_shut u0_50 trivial
theorem a0_51 : Closes C0 J w0_51 b0_51 h0_51 := unit_shut u0_51 ⟨a0_50, trivial⟩
theorem a0_52 : Closes C0 J w0_52 b0_52 h0_52 := unit_shut u0_52 trivial
theorem a0_53 : Closes C0 J w0_53 b0_53 h0_53 := unit_shut u0_53 trivial
theorem a0_54 : Closes C0 J w0_54 b0_54 h0_54 := unit_shut u0_54 ⟨a0_51, a0_52, a0_53, trivial⟩
theorem a0_55 : Closes C0 J w0_55 b0_55 h0_55 := unit_shut u0_55 trivial
theorem a0_56 : Closes C0 J w0_56 b0_56 h0_56 := unit_shut u0_56 trivial
theorem a0_57 : Closes C0 J w0_57 b0_57 h0_57 := unit_shut u0_57 trivial
theorem a0_58 : Closes C0 J w0_58 b0_58 h0_58 := unit_shut u0_58 ⟨a0_55, a0_56, a0_57, trivial⟩
theorem a0_59 : Closes C0 J w0_59 b0_59 h0_59 := unit_shut u0_59 trivial
theorem a0_60 : Closes C0 J w0_60 b0_60 h0_60 := unit_shut u0_60 trivial
theorem a0_61 : Closes C0 J w0_61 b0_61 h0_61 := unit_shut u0_61 trivial
theorem a0_62 : Closes C0 J w0_62 b0_62 h0_62 := unit_shut u0_62 trivial
theorem a0_63 : Closes C0 J w0_63 b0_63 h0_63 := unit_shut u0_63 ⟨a0_61, a0_62, trivial⟩
theorem a0_64 : Closes C0 J w0_64 b0_64 h0_64 := unit_shut u0_64 trivial
theorem a0_65 : Closes C0 J w0_65 b0_65 h0_65 := unit_shut u0_65 trivial
theorem a0_66 : Closes C0 J w0_66 b0_66 h0_66 := unit_shut u0_66 ⟨a0_63, a0_64, a0_65, trivial⟩
theorem a0_67 : Closes C0 J w0_67 b0_67 h0_67 := unit_shut u0_67 trivial
theorem a0_68 : Closes C0 J w0_68 b0_68 h0_68 := unit_shut u0_68 ⟨a0_22, a0_37, a0_47, a0_48, a0_49, a0_54, a0_58, a0_59, a0_60, a0_66, a0_67, trivial⟩
theorem a0_69 : Closes C0 J w0_69 b0_69 h0_69 := unit_shut u0_69 trivial
theorem a0_70 : Closes C0 J w0_70 b0_70 h0_70 := unit_shut u0_70 ⟨a0_69, trivial⟩
theorem a0_71 : Closes C0 J w0_71 b0_71 h0_71 := unit_shut u0_71 trivial
theorem a0_72 : Closes C0 J w0_72 b0_72 h0_72 := unit_shut u0_72 trivial
theorem a0_73 : Closes C0 J w0_73 b0_73 h0_73 := unit_shut u0_73 ⟨a0_72, trivial⟩
theorem a0_74 : Closes C0 J w0_74 b0_74 h0_74 := unit_shut u0_74 ⟨a0_70, a0_71, a0_73, trivial⟩
theorem a0_75 : Closes C0 J w0_75 b0_75 h0_75 := unit_shut u0_75 trivial
theorem a0_76 : Closes C0 J w0_76 b0_76 h0_76 := unit_shut u0_76 ⟨a0_75, trivial⟩
theorem a0_77 : Closes C0 J w0_77 b0_77 h0_77 := unit_shut u0_77 trivial
theorem a0_78 : Closes C0 J w0_78 b0_78 h0_78 := unit_shut u0_78 trivial
theorem a0_79 : Closes C0 J w0_79 b0_79 h0_79 := unit_shut u0_79 trivial
theorem a0_80 : Closes C0 J w0_80 b0_80 h0_80 := unit_shut u0_80 trivial
theorem a0_81 : Closes C0 J w0_81 b0_81 h0_81 := unit_shut u0_81 ⟨a0_74, a0_76, a0_77, a0_78, a0_79, a0_80, trivial⟩
theorem a0_82 : Closes C0 J w0_82 b0_82 h0_82 := unit_shut u0_82 trivial
theorem a0_83 : Closes C0 J w0_83 b0_83 h0_83 := unit_shut u0_83 trivial
theorem a0_84 : Closes C0 J w0_84 b0_84 h0_84 := unit_shut u0_84 ⟨a0_82, a0_83, trivial⟩
theorem a0_85 : Closes C0 J w0_85 b0_85 h0_85 := unit_shut u0_85 trivial
theorem a0_86 : Closes C0 J w0_86 b0_86 h0_86 := unit_shut u0_86 trivial
theorem a0_87 : Closes C0 J w0_87 b0_87 h0_87 := unit_shut u0_87 ⟨a0_84, a0_85, a0_86, trivial⟩
theorem a0_88 : Closes C0 J w0_88 b0_88 h0_88 := unit_shut u0_88 ⟨a0_87, trivial⟩
theorem a0_89 : Closes C0 J w0_89 b0_89 h0_89 := unit_shut u0_89 trivial
theorem a0_90 : Closes C0 J w0_90 b0_90 h0_90 := unit_shut u0_90 trivial
theorem a0_91 : Closes C0 J w0_91 b0_91 h0_91 := unit_shut u0_91 ⟨a0_89, a0_90, trivial⟩
theorem a0_92 : Closes C0 J w0_92 b0_92 h0_92 := unit_shut u0_92 trivial
theorem a0_93 : Closes C0 J w0_93 b0_93 h0_93 := unit_shut u0_93 trivial
theorem a0_94 : Closes C0 J w0_94 b0_94 h0_94 := unit_shut u0_94 ⟨a0_91, a0_92, a0_93, trivial⟩
theorem a0_95 : Closes C0 J w0_95 b0_95 h0_95 := unit_shut u0_95 ⟨a0_94, trivial⟩
theorem a0_96 : Closes C0 J w0_96 b0_96 h0_96 := unit_shut u0_96 trivial
theorem a0_97 : Closes C0 J w0_97 b0_97 h0_97 := unit_shut u0_97 ⟨a0_96, trivial⟩
theorem a0_98 : Closes C0 J w0_98 b0_98 h0_98 := unit_shut u0_98 trivial
theorem a0_99 : Closes C0 J w0_99 b0_99 h0_99 := unit_shut u0_99 ⟨a0_98, trivial⟩
theorem a0_100 : Closes C0 J w0_100 b0_100 h0_100 := unit_shut u0_100 trivial
theorem a0_101 : Closes C0 J w0_101 b0_101 h0_101 := unit_shut u0_101 ⟨a0_100, trivial⟩
theorem a0_102 : Closes C0 J w0_102 b0_102 h0_102 := unit_shut u0_102 ⟨a0_81, a0_88, a0_95, a0_97, a0_99, a0_101, trivial⟩
theorem a0_103 : Closes C0 J w0_103 b0_103 h0_103 := unit_shut u0_103 trivial
theorem a0_104 : Closes C0 J w0_104 b0_104 h0_104 := unit_shut u0_104 trivial
theorem a0_105 : Closes C0 J w0_105 b0_105 h0_105 := unit_shut u0_105 trivial
theorem a0_106 : Closes C0 J w0_106 b0_106 h0_106 := unit_shut u0_106 ⟨a0_103, a0_104, a0_105, trivial⟩
theorem a0_107 : Closes C0 J w0_107 b0_107 h0_107 := unit_shut u0_107 trivial
theorem a0_108 : Closes C0 J w0_108 b0_108 h0_108 := unit_shut u0_108 ⟨a0_107, trivial⟩
theorem a0_109 : Closes C0 J w0_109 b0_109 h0_109 := unit_shut u0_109 trivial
theorem a0_110 : Closes C0 J w0_110 b0_110 h0_110 := unit_shut u0_110 trivial
theorem a0_111 : Closes C0 J w0_111 b0_111 h0_111 := unit_shut u0_111 trivial
theorem a0_112 : Closes C0 J w0_112 b0_112 h0_112 := unit_shut u0_112 trivial
theorem a0_113 : Closes C0 J w0_113 b0_113 h0_113 := unit_shut u0_113 trivial
theorem a0_114 : Closes C0 J w0_114 b0_114 h0_114 := unit_shut u0_114 ⟨a0_111, a0_112, a0_113, trivial⟩
theorem a0_115 : Closes C0 J w0_115 b0_115 h0_115 := unit_shut u0_115 ⟨a0_106, a0_108, a0_109, a0_110, a0_114, trivial⟩
theorem a0_116 : Closes C0 J w0_116 b0_116 h0_116 := unit_shut u0_116 trivial
theorem a0_117 : Closes C0 J w0_117 b0_117 h0_117 := unit_shut u0_117 trivial
theorem a0_118 : Closes C0 J w0_118 b0_118 h0_118 := unit_shut u0_118 ⟨a0_116, a0_117, trivial⟩
theorem a0_119 : Closes C0 J w0_119 b0_119 h0_119 := unit_shut u0_119 trivial
theorem a0_120 : Closes C0 J w0_120 b0_120 h0_120 := unit_shut u0_120 trivial
theorem a0_121 : Closes C0 J w0_121 b0_121 h0_121 := unit_shut u0_121 ⟨a0_118, a0_119, a0_120, trivial⟩
theorem a0_122 : Closes C0 J w0_122 b0_122 h0_122 := unit_shut u0_122 trivial
theorem a0_123 : Closes C0 J w0_123 b0_123 h0_123 := unit_shut u0_123 trivial
theorem a0_124 : Closes C0 J w0_124 b0_124 h0_124 := unit_shut u0_124 trivial
theorem a0_125 : Closes C0 J w0_125 b0_125 h0_125 := unit_shut u0_125 ⟨a0_123, a0_124, trivial⟩
theorem a0_126 : Closes C0 J w0_126 b0_126 h0_126 := unit_shut u0_126 trivial
theorem a0_127 : Closes C0 J w0_127 b0_127 h0_127 := unit_shut u0_127 ⟨a0_125, a0_126, trivial⟩
theorem a0_128 : Closes C0 J w0_128 b0_128 h0_128 := unit_shut u0_128 trivial
theorem a0_129 : Closes C0 J w0_129 b0_129 h0_129 := unit_shut u0_129 trivial
theorem a0_130 : Closes C0 J w0_130 b0_130 h0_130 := unit_shut u0_130 ⟨a0_127, a0_128, a0_129, trivial⟩
theorem a0_131 : Closes C0 J w0_131 b0_131 h0_131 := unit_shut u0_131 trivial
theorem a0_132 : Closes C0 J w0_132 b0_132 h0_132 := unit_shut u0_132 ⟨a0_131, trivial⟩
theorem a0_133 : Closes C0 J w0_133 b0_133 h0_133 := unit_shut u0_133 trivial
theorem a0_134 : Closes C0 J w0_134 b0_134 h0_134 := unit_shut u0_134 ⟨a0_133, trivial⟩
theorem a0_135 : Closes C0 J w0_135 b0_135 h0_135 := unit_shut u0_135 trivial
theorem a0_136 : Closes C0 J w0_136 b0_136 h0_136 := unit_shut u0_136 trivial
theorem a0_137 : Closes C0 J w0_137 b0_137 h0_137 := unit_shut u0_137 ⟨a0_135, a0_136, trivial⟩
theorem a0_138 : Closes C0 J w0_138 b0_138 h0_138 := unit_shut u0_138 trivial
theorem a0_139 : Closes C0 J w0_139 b0_139 h0_139 := unit_shut u0_139 trivial
theorem a0_140 : Closes C0 J w0_140 b0_140 h0_140 := unit_shut u0_140 ⟨a0_137, a0_138, a0_139, trivial⟩
theorem a0_141 : Closes C0 J w0_141 b0_141 h0_141 := unit_shut u0_141 trivial
theorem a0_142 : Closes C0 J w0_142 b0_142 h0_142 := unit_shut u0_142 ⟨a0_140, a0_141, trivial⟩
theorem a0_143 : Closes C0 J w0_143 b0_143 h0_143 := unit_shut u0_143 trivial
theorem a0_144 : Closes C0 J w0_144 b0_144 h0_144 := unit_shut u0_144 ⟨a0_143, trivial⟩
theorem a0_145 : Closes C0 J w0_145 b0_145 h0_145 := unit_shut u0_145 ⟨a0_142, a0_144, trivial⟩
theorem a0_146 : Closes C0 J w0_146 b0_146 h0_146 := unit_shut u0_146 trivial
theorem a0_147 : Closes C0 J w0_147 b0_147 h0_147 := unit_shut u0_147 ⟨a0_146, trivial⟩
theorem a0_148 : Closes C0 J w0_148 b0_148 h0_148 := unit_shut u0_148 trivial
theorem a0_149 : Closes C0 J w0_149 b0_149 h0_149 := unit_shut u0_149 trivial
theorem a0_150 : Closes C0 J w0_150 b0_150 h0_150 := unit_shut u0_150 trivial
theorem a0_151 : Closes C0 J w0_151 b0_151 h0_151 := unit_shut u0_151 ⟨a0_150, trivial⟩
theorem a0_152 : Closes C0 J w0_152 b0_152 h0_152 := unit_shut u0_152 ⟨a0_147, a0_148, a0_149, a0_151, trivial⟩
theorem a0_153 : Closes C0 J w0_153 b0_153 h0_153 := unit_shut u0_153 trivial
theorem a0_154 : Closes C0 J w0_154 b0_154 h0_154 := unit_shut u0_154 ⟨a0_153, trivial⟩
theorem a0_155 : Closes C0 J w0_155 b0_155 h0_155 := unit_shut u0_155 trivial
theorem a0_156 : Closes C0 J w0_156 b0_156 h0_156 := unit_shut u0_156 trivial
theorem a0_157 : Closes C0 J w0_157 b0_157 h0_157 := unit_shut u0_157 ⟨a0_156, trivial⟩
theorem a0_158 : Closes C0 J w0_158 b0_158 h0_158 := unit_shut u0_158 ⟨a0_152, a0_154, a0_155, a0_157, trivial⟩
theorem a0_159 : Closes C0 J w0_159 b0_159 h0_159 := unit_shut u0_159 trivial
theorem a0_160 : Closes C0 J w0_160 b0_160 h0_160 := unit_shut u0_160 trivial
theorem a0_161 : Closes C0 J w0_161 b0_161 h0_161 := unit_shut u0_161 ⟨a0_159, a0_160, trivial⟩
theorem a0_162 : Closes C0 J w0_162 b0_162 h0_162 := unit_shut u0_162 trivial
theorem a0_163 : Closes C0 J w0_163 b0_163 h0_163 := unit_shut u0_163 trivial
theorem a0_164 : Closes C0 J w0_164 b0_164 h0_164 := unit_shut u0_164 ⟨a0_163, trivial⟩
theorem a0_165 : Closes C0 J w0_165 b0_165 h0_165 := unit_shut u0_165 trivial
theorem a0_166 : Closes C0 J w0_166 b0_166 h0_166 := unit_shut u0_166 ⟨a0_165, trivial⟩
theorem a0_167 : Closes C0 J w0_167 b0_167 h0_167 := unit_shut u0_167 ⟨a0_161, a0_162, a0_164, a0_166, trivial⟩
theorem a0_168 : Closes C0 J w0_168 b0_168 h0_168 := unit_shut u0_168 trivial
theorem a0_169 : Closes C0 J w0_169 b0_169 h0_169 := unit_shut u0_169 ⟨a0_168, trivial⟩
theorem a0_170 : Closes C0 J w0_170 b0_170 h0_170 := unit_shut u0_170 ⟨a0_167, a0_169, trivial⟩
theorem a0_171 : Closes C0 J w0_171 b0_171 h0_171 := unit_shut u0_171 trivial
theorem a0_172 : Closes C0 J w0_172 b0_172 h0_172 := unit_shut u0_172 ⟨a0_171, trivial⟩
theorem a0_173 : Closes C0 J w0_173 b0_173 h0_173 := unit_shut u0_173 ⟨a0_68, a0_102, a0_115, a0_121, a0_122, a0_130, a0_132, a0_134, a0_145, a0_158, a0_170, a0_172, trivial⟩
theorem a0_174 : Closes C0 J w0_174 b0_174 h0_174 := unit_shut u0_174 trivial
theorem a0_175 : Closes C0 J w0_175 b0_175 h0_175 := unit_shut u0_175 trivial
theorem a0_176 : Closes C0 J w0_176 b0_176 h0_176 := unit_shut u0_176 trivial
theorem a0_177 : Closes C0 J w0_177 b0_177 h0_177 := unit_shut u0_177 ⟨a0_174, a0_175, a0_176, trivial⟩
theorem a0_178 : Closes C0 J w0_178 b0_178 h0_178 := unit_shut u0_178 trivial
theorem a0_179 : Closes C0 J w0_179 b0_179 h0_179 := unit_shut u0_179 ⟨a0_178, trivial⟩
theorem a0_180 : Closes C0 J w0_180 b0_180 h0_180 := unit_shut u0_180 trivial
theorem a0_181 : Closes C0 J w0_181 b0_181 h0_181 := unit_shut u0_181 ⟨a0_180, trivial⟩
theorem a0_182 : Closes C0 J w0_182 b0_182 h0_182 := unit_shut u0_182 trivial
theorem a0_183 : Closes C0 J w0_183 b0_183 h0_183 := unit_shut u0_183 ⟨a0_177, a0_179, a0_181, a0_182, trivial⟩
theorem a0_184 : Closes C0 J w0_184 b0_184 h0_184 := unit_shut u0_184 trivial
theorem a0_185 : Closes C0 J w0_185 b0_185 h0_185 := unit_shut u0_185 trivial
theorem a0_186 : Closes C0 J w0_186 b0_186 h0_186 := unit_shut u0_186 ⟨a0_183, a0_184, a0_185, trivial⟩
theorem a0_187 : Closes C0 J w0_187 b0_187 h0_187 := unit_shut u0_187 trivial
theorem a0_188 : Closes C0 J w0_188 b0_188 h0_188 := unit_shut u0_188 ⟨a0_187, trivial⟩
theorem a0_189 : Closes C0 J w0_189 b0_189 h0_189 := unit_shut u0_189 trivial
theorem a0_190 : Closes C0 J w0_190 b0_190 h0_190 := unit_shut u0_190 trivial
theorem a0_191 : Closes C0 J w0_191 b0_191 h0_191 := unit_shut u0_191 trivial
theorem a0_192 : Closes C0 J w0_192 b0_192 h0_192 := unit_shut u0_192 ⟨a0_191, trivial⟩
theorem a0_193 : Closes C0 J w0_193 b0_193 h0_193 := unit_shut u0_193 ⟨a0_188, a0_189, a0_190, a0_192, trivial⟩
theorem a0_194 : Closes C0 J w0_194 b0_194 h0_194 := unit_shut u0_194 trivial
theorem a0_195 : Closes C0 J w0_195 b0_195 h0_195 := unit_shut u0_195 ⟨a0_194, trivial⟩
theorem a0_196 : Closes C0 J w0_196 b0_196 h0_196 := unit_shut u0_196 trivial
theorem a0_197 : Closes C0 J w0_197 b0_197 h0_197 := unit_shut u0_197 trivial
theorem a0_198 : Closes C0 J w0_198 b0_198 h0_198 := unit_shut u0_198 ⟨a0_195, a0_196, a0_197, trivial⟩
theorem a0_199 : Closes C0 J w0_199 b0_199 h0_199 := unit_shut u0_199 trivial
theorem a0_200 : Closes C0 J w0_200 b0_200 h0_200 := unit_shut u0_200 ⟨a0_199, trivial⟩
theorem a0_201 : Closes C0 J w0_201 b0_201 h0_201 := unit_shut u0_201 ⟨a0_198, a0_200, trivial⟩
theorem a0_202 : Closes C0 J w0_202 b0_202 h0_202 := unit_shut u0_202 trivial
theorem a0_203 : Closes C0 J w0_203 b0_203 h0_203 := unit_shut u0_203 ⟨a0_202, trivial⟩
theorem a0_204 : Closes C0 J w0_204 b0_204 h0_204 := unit_shut u0_204 trivial
theorem a0_205 : Closes C0 J w0_205 b0_205 h0_205 := unit_shut u0_205 ⟨a0_204, trivial⟩
theorem a0_206 : Closes C0 J w0_206 b0_206 h0_206 := unit_shut u0_206 ⟨a0_186, a0_193, a0_201, a0_203, a0_205, trivial⟩
theorem a0_207 : Closes C0 J w0_207 b0_207 h0_207 := unit_shut u0_207 trivial
theorem a0_208 : Closes C0 J w0_208 b0_208 h0_208 := unit_shut u0_208 ⟨a0_207, trivial⟩
theorem a0_209 : Closes C0 J w0_209 b0_209 h0_209 := unit_shut u0_209 trivial
theorem a0_210 : Closes C0 J w0_210 b0_210 h0_210 := unit_shut u0_210 ⟨a0_208, a0_209, trivial⟩
theorem a0_211 : Closes C0 J w0_211 b0_211 h0_211 := unit_shut u0_211 trivial
theorem a0_212 : Closes C0 J w0_212 b0_212 h0_212 := unit_shut u0_212 trivial
theorem a0_213 : Closes C0 J w0_213 b0_213 h0_213 := unit_shut u0_213 ⟨a0_210, a0_211, a0_212, trivial⟩
theorem a0_214 : Closes C0 J w0_214 b0_214 h0_214 := unit_shut u0_214 trivial
theorem a0_215 : Closes C0 J w0_215 b0_215 h0_215 := unit_shut u0_215 ⟨a0_213, a0_214, trivial⟩
theorem a0_216 : Closes C0 J w0_216 b0_216 h0_216 := unit_shut u0_216 trivial
theorem a0_217 : Closes C0 J w0_217 b0_217 h0_217 := unit_shut u0_217 ⟨a0_216, trivial⟩
theorem a0_218 : Closes C0 J w0_218 b0_218 h0_218 := unit_shut u0_218 ⟨a0_215, a0_217, trivial⟩
theorem a0_219 : Closes C0 J w0_219 b0_219 h0_219 := unit_shut u0_219 trivial
theorem a0_220 : Closes C0 J w0_220 b0_220 h0_220 := unit_shut u0_220 ⟨a0_219, trivial⟩
theorem a0_221 : Closes C0 J w0_221 b0_221 h0_221 := unit_shut u0_221 trivial
theorem a0_222 : Closes C0 J w0_222 b0_222 h0_222 := unit_shut u0_222 ⟨a0_220, a0_221, trivial⟩
theorem a0_223 : Closes C0 J w0_223 b0_223 h0_223 := unit_shut u0_223 trivial
theorem a0_224 : Closes C0 J w0_224 b0_224 h0_224 := unit_shut u0_224 trivial
theorem a0_225 : Closes C0 J w0_225 b0_225 h0_225 := unit_shut u0_225 ⟨a0_224, trivial⟩
theorem a0_226 : Closes C0 J w0_226 b0_226 h0_226 := unit_shut u0_226 ⟨a0_222, a0_223, a0_225, trivial⟩
theorem a0_227 : Closes C0 J w0_227 b0_227 h0_227 := unit_shut u0_227 trivial
theorem a0_228 : Closes C0 J w0_228 b0_228 h0_228 := unit_shut u0_228 ⟨a0_227, trivial⟩
theorem a0_229 : Closes C0 J w0_229 b0_229 h0_229 := unit_shut u0_229 ⟨a0_226, a0_228, trivial⟩
theorem a0_230 : Closes C0 J w0_230 b0_230 h0_230 := unit_shut u0_230 trivial
theorem a0_231 : Closes C0 J w0_231 b0_231 h0_231 := unit_shut u0_231 ⟨a0_230, trivial⟩
theorem a0_232 : Closes C0 J w0_232 b0_232 h0_232 := unit_shut u0_232 trivial
theorem a0_233 : Closes C0 J w0_233 b0_233 h0_233 := unit_shut u0_233 ⟨a0_232, trivial⟩
theorem a0_234 : Closes C0 J w0_234 b0_234 h0_234 := unit_shut u0_234 trivial
theorem a0_235 : Closes C0 J w0_235 b0_235 h0_235 := unit_shut u0_235 ⟨a0_234, trivial⟩
theorem a0_236 : Closes C0 J w0_236 b0_236 h0_236 := unit_shut u0_236 ⟨a0_206, a0_218, a0_229, a0_231, a0_233, a0_235, trivial⟩
theorem a0_237 : Closes C0 J w0_237 b0_237 h0_237 := unit_shut u0_237 trivial
theorem a0_238 : Closes C0 J w0_238 b0_238 h0_238 := unit_shut u0_238 ⟨a0_237, trivial⟩
theorem a0_239 : Closes C0 J w0_239 b0_239 h0_239 := unit_shut u0_239 trivial
theorem a0_240 : Closes C0 J w0_240 b0_240 h0_240 := unit_shut u0_240 trivial
theorem a0_241 : Closes C0 J w0_241 b0_241 h0_241 := unit_shut u0_241 trivial
theorem a0_242 : Closes C0 J w0_242 b0_242 h0_242 := unit_shut u0_242 ⟨a0_241, trivial⟩
theorem a0_243 : Closes C0 J w0_243 b0_243 h0_243 := unit_shut u0_243 ⟨a0_238, a0_239, a0_240, a0_242, trivial⟩
theorem a0_244 : Closes C0 J w0_244 b0_244 h0_244 := unit_shut u0_244 trivial
theorem a0_245 : Closes C0 J w0_245 b0_245 h0_245 := unit_shut u0_245 ⟨a0_244, trivial⟩
theorem a0_246 : Closes C0 J w0_246 b0_246 h0_246 := unit_shut u0_246 trivial
theorem a0_247 : Closes C0 J w0_247 b0_247 h0_247 := unit_shut u0_247 trivial
theorem a0_248 : Closes C0 J w0_248 b0_248 h0_248 := unit_shut u0_248 ⟨a0_247, trivial⟩
theorem a0_249 : Closes C0 J w0_249 b0_249 h0_249 := unit_shut u0_249 ⟨a0_243, a0_245, a0_246, a0_248, trivial⟩
theorem a0_250 : Closes C0 J w0_250 b0_250 h0_250 := unit_shut u0_250 trivial
theorem a0_251 : Closes C0 J w0_251 b0_251 h0_251 := unit_shut u0_251 ⟨a0_250, trivial⟩
theorem a0_252 : Closes C0 J w0_252 b0_252 h0_252 := unit_shut u0_252 ⟨a0_249, a0_251, trivial⟩
theorem a0_253 : Closes C0 J w0_253 b0_253 h0_253 := unit_shut u0_253 ⟨a0_173, a0_236, a0_252, trivial⟩
theorem c0 : (⟨R0, C0⟩ : Stage).Closed J N := closed_shut e0 h28 a0_253
theorem a1_0 : Closes C0 J w1_0 b1_0 h1_0 := unit_shut u1_0 trivial
theorem a1_1 : Closes C0 J w1_1 b1_1 h1_1 := unit_shut u1_1 trivial
theorem a1_2 : Closes C0 J w1_2 b1_2 h1_2 := unit_shut u1_2 trivial
theorem a1_3 : Closes C0 J w1_3 b1_3 h1_3 := unit_shut u1_3 trivial
theorem a1_4 : Closes C0 J w1_4 b1_4 h1_4 := unit_shut u1_4 trivial
theorem a1_5 : Closes C0 J w1_5 b1_5 h1_5 := unit_shut u1_5 trivial
theorem a1_6 : Closes C0 J w1_6 b1_6 h1_6 := unit_shut u1_6 trivial
theorem a1_7 : Closes C0 J w1_7 b1_7 h1_7 := unit_shut u1_7 ⟨a1_5, a1_6, trivial⟩
theorem a1_8 : Closes C0 J w1_8 b1_8 h1_8 := unit_shut u1_8 trivial
theorem a1_9 : Closes C0 J w1_9 b1_9 h1_9 := unit_shut u1_9 ⟨a1_8, trivial⟩
theorem a1_10 : Closes C0 J w1_10 b1_10 h1_10 := unit_shut u1_10 trivial
theorem a1_11 : Closes C0 J w1_11 b1_11 h1_11 := unit_shut u1_11 trivial
theorem a1_12 : Closes C0 J w1_12 b1_12 h1_12 := unit_shut u1_12 trivial
theorem a1_13 : Closes C0 J w1_13 b1_13 h1_13 := unit_shut u1_13 ⟨a1_0, a1_1, a1_2, a1_3, a1_4, a1_7, a1_9, a1_10, a1_11, a1_12, trivial⟩
theorem a1_14 : Closes C0 J w1_14 b1_14 h1_14 := unit_shut u1_14 trivial
theorem a1_15 : Closes C0 J w1_15 b1_15 h1_15 := unit_shut u1_15 trivial
theorem a1_16 : Closes C0 J w1_16 b1_16 h1_16 := unit_shut u1_16 ⟨a1_14, a1_15, trivial⟩
theorem a1_17 : Closes C0 J w1_17 b1_17 h1_17 := unit_shut u1_17 trivial
theorem a1_18 : Closes C0 J w1_18 b1_18 h1_18 := unit_shut u1_18 trivial
theorem a1_19 : Closes C0 J w1_19 b1_19 h1_19 := unit_shut u1_19 trivial
theorem a1_20 : Closes C0 J w1_20 b1_20 h1_20 := unit_shut u1_20 trivial
theorem a1_21 : Closes C0 J w1_21 b1_21 h1_21 := unit_shut u1_21 ⟨a1_13, a1_16, a1_17, a1_18, a1_19, a1_20, trivial⟩
theorem a1_22 : Closes C0 J w1_22 b1_22 h1_22 := unit_shut u1_22 trivial
theorem a1_23 : Closes C0 J w1_23 b1_23 h1_23 := unit_shut u1_23 ⟨a1_22, trivial⟩
theorem a1_24 : Closes C0 J w1_24 b1_24 h1_24 := unit_shut u1_24 ⟨a1_23, trivial⟩
theorem a1_25 : Closes C0 J w1_25 b1_25 h1_25 := unit_shut u1_25 trivial
theorem a1_26 : Closes C0 J w1_26 b1_26 h1_26 := unit_shut u1_26 trivial
theorem a1_27 : Closes C0 J w1_27 b1_27 h1_27 := unit_shut u1_27 trivial
theorem a1_28 : Closes C0 J w1_28 b1_28 h1_28 := unit_shut u1_28 ⟨a1_24, a1_25, a1_26, a1_27, trivial⟩
theorem a1_29 : Closes C0 J w1_29 b1_29 h1_29 := unit_shut u1_29 trivial
theorem a1_30 : Closes C0 J w1_30 b1_30 h1_30 := unit_shut u1_30 ⟨a1_29, trivial⟩
theorem a1_31 : Closes C0 J w1_31 b1_31 h1_31 := unit_shut u1_31 ⟨a1_30, trivial⟩
theorem a1_32 : Closes C0 J w1_32 b1_32 h1_32 := unit_shut u1_32 trivial
theorem a1_33 : Closes C0 J w1_33 b1_33 h1_33 := unit_shut u1_33 trivial
theorem a1_34 : Closes C0 J w1_34 b1_34 h1_34 := unit_shut u1_34 ⟨a1_31, a1_32, a1_33, trivial⟩
theorem a1_35 : Closes C0 J w1_35 b1_35 h1_35 := unit_shut u1_35 trivial
theorem a1_36 : Closes C0 J w1_36 b1_36 h1_36 := unit_shut u1_36 trivial
theorem a1_37 : Closes C0 J w1_37 b1_37 h1_37 := unit_shut u1_37 ⟨a1_34, a1_35, a1_36, trivial⟩
theorem a1_38 : Closes C0 J w1_38 b1_38 h1_38 := unit_shut u1_38 trivial
theorem a1_39 : Closes C0 J w1_39 b1_39 h1_39 := unit_shut u1_39 trivial
theorem a1_40 : Closes C0 J w1_40 b1_40 h1_40 := unit_shut u1_40 trivial
theorem a1_41 : Closes C0 J w1_41 b1_41 h1_41 := unit_shut u1_41 ⟨a1_39, a1_40, trivial⟩
theorem a1_42 : Closes C0 J w1_42 b1_42 h1_42 := unit_shut u1_42 trivial
theorem a1_43 : Closes C0 J w1_43 b1_43 h1_43 := unit_shut u1_43 trivial
theorem a1_44 : Closes C0 J w1_44 b1_44 h1_44 := unit_shut u1_44 ⟨a1_41, a1_42, a1_43, trivial⟩
theorem a1_45 : Closes C0 J w1_45 b1_45 h1_45 := unit_shut u1_45 trivial
theorem a1_46 : Closes C0 J w1_46 b1_46 h1_46 := unit_shut u1_46 ⟨a1_45, trivial⟩
theorem a1_47 : Closes C0 J w1_47 b1_47 h1_47 := unit_shut u1_47 trivial
theorem a1_48 : Closes C0 J w1_48 b1_48 h1_48 := unit_shut u1_48 ⟨a1_47, trivial⟩
theorem a1_49 : Closes C0 J w1_49 b1_49 h1_49 := unit_shut u1_49 trivial
theorem a1_50 : Closes C0 J w1_50 b1_50 h1_50 := unit_shut u1_50 ⟨a1_49, trivial⟩
theorem a1_51 : Closes C0 J w1_51 b1_51 h1_51 := unit_shut u1_51 ⟨a1_44, a1_46, a1_48, a1_50, trivial⟩
theorem a1_52 : Closes C0 J w1_52 b1_52 h1_52 := unit_shut u1_52 trivial
theorem a1_53 : Closes C0 J w1_53 b1_53 h1_53 := unit_shut u1_53 trivial
theorem a1_54 : Closes C0 J w1_54 b1_54 h1_54 := unit_shut u1_54 ⟨a1_53, trivial⟩
theorem a1_55 : Closes C0 J w1_55 b1_55 h1_55 := unit_shut u1_55 ⟨a1_21, a1_28, a1_37, a1_38, a1_51, a1_52, a1_54, trivial⟩
theorem a1_56 : Closes C0 J w1_56 b1_56 h1_56 := unit_shut u1_56 trivial
theorem a1_57 : Closes C0 J w1_57 b1_57 h1_57 := unit_shut u1_57 ⟨a1_56, trivial⟩
theorem a1_58 : Closes C0 J w1_58 b1_58 h1_58 := unit_shut u1_58 trivial
theorem a1_59 : Closes C0 J w1_59 b1_59 h1_59 := unit_shut u1_59 trivial
theorem a1_60 : Closes C0 J w1_60 b1_60 h1_60 := unit_shut u1_60 trivial
theorem a1_61 : Closes C0 J w1_61 b1_61 h1_61 := unit_shut u1_61 ⟨a1_57, a1_58, a1_59, a1_60, trivial⟩
theorem a1_62 : Closes C0 J w1_62 b1_62 h1_62 := unit_shut u1_62 trivial
theorem a1_63 : Closes C0 J w1_63 b1_63 h1_63 := unit_shut u1_63 ⟨a1_62, trivial⟩
theorem a1_64 : Closes C0 J w1_64 b1_64 h1_64 := unit_shut u1_64 trivial
theorem a1_65 : Closes C0 J w1_65 b1_65 h1_65 := unit_shut u1_65 ⟨a1_64, trivial⟩
theorem a1_66 : Closes C0 J w1_66 b1_66 h1_66 := unit_shut u1_66 trivial
theorem a1_67 : Closes C0 J w1_67 b1_67 h1_67 := unit_shut u1_67 ⟨a1_66, trivial⟩
theorem a1_68 : Closes C0 J w1_68 b1_68 h1_68 := unit_shut u1_68 ⟨a1_61, a1_63, a1_65, a1_67, trivial⟩
theorem a1_69 : Closes C0 J w1_69 b1_69 h1_69 := unit_shut u1_69 trivial
theorem a1_70 : Closes C0 J w1_70 b1_70 h1_70 := unit_shut u1_70 ⟨a1_69, trivial⟩
theorem a1_71 : Closes C0 J w1_71 b1_71 h1_71 := unit_shut u1_71 ⟨a1_68, a1_70, trivial⟩
theorem a1_72 : Closes C0 J w1_72 b1_72 h1_72 := unit_shut u1_72 trivial
theorem a1_73 : Closes C0 J w1_73 b1_73 h1_73 := unit_shut u1_73 ⟨a1_72, trivial⟩
theorem a1_74 : Closes C0 J w1_74 b1_74 h1_74 := unit_shut u1_74 ⟨a1_55, a1_71, a1_73, trivial⟩
theorem c1 : (⟨R1, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a1_74
theorem a2_0 : Closes C0 J w2_0 b2_0 h2_0 := unit_shut u2_0 trivial
theorem a2_1 : Closes C0 J w2_1 b2_1 h2_1 := unit_shut u2_1 ⟨a2_0, trivial⟩
theorem a2_2 : Closes C0 J w2_2 b2_2 h2_2 := unit_shut u2_2 trivial
theorem a2_3 : Closes C0 J w2_3 b2_3 h2_3 := unit_shut u2_3 trivial
theorem a2_4 : Closes C0 J w2_4 b2_4 h2_4 := unit_shut u2_4 ⟨a2_1, a2_2, a2_3, trivial⟩
theorem a2_5 : Closes C0 J w2_5 b2_5 h2_5 := unit_shut u2_5 trivial
theorem a2_6 : Closes C0 J w2_6 b2_6 h2_6 := unit_shut u2_6 trivial
theorem a2_7 : Closes C0 J w2_7 b2_7 h2_7 := unit_shut u2_7 trivial
theorem a2_8 : Closes C0 J w2_8 b2_8 h2_8 := unit_shut u2_8 ⟨a2_4, a2_5, a2_6, a2_7, trivial⟩
theorem a2_9 : Closes C0 J w2_9 b2_9 h2_9 := unit_shut u2_9 trivial
theorem a2_10 : Closes C0 J w2_10 b2_10 h2_10 := unit_shut u2_10 ⟨a2_9, trivial⟩
theorem a2_11 : Closes C0 J w2_11 b2_11 h2_11 := unit_shut u2_11 trivial
theorem a2_12 : Closes C0 J w2_12 b2_12 h2_12 := unit_shut u2_12 ⟨a2_11, trivial⟩
theorem a2_13 : Closes C0 J w2_13 b2_13 h2_13 := unit_shut u2_13 trivial
theorem a2_14 : Closes C0 J w2_14 b2_14 h2_14 := unit_shut u2_14 ⟨a2_13, trivial⟩
theorem a2_15 : Closes C0 J w2_15 b2_15 h2_15 := unit_shut u2_15 ⟨a2_8, a2_10, a2_12, a2_14, trivial⟩
theorem c2 : (⟨R2, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a2_15
theorem a3_0 : Closes C0 J w3_0 b3_0 h3_0 := unit_shut u3_0 trivial
theorem a3_1 : Closes C0 J w3_1 b3_1 h3_1 := unit_shut u3_1 ⟨a3_0, trivial⟩
theorem a3_2 : Closes C0 J w3_2 b3_2 h3_2 := unit_shut u3_2 ⟨a3_1, trivial⟩
theorem a3_3 : Closes C0 J w3_3 b3_3 h3_3 := unit_shut u3_3 trivial
theorem a3_4 : Closes C0 J w3_4 b3_4 h3_4 := unit_shut u3_4 trivial
theorem a3_5 : Closes C0 J w3_5 b3_5 h3_5 := unit_shut u3_5 ⟨a3_2, a3_3, a3_4, trivial⟩
theorem a3_6 : Closes C0 J w3_6 b3_6 h3_6 := unit_shut u3_6 trivial
theorem a3_7 : Closes C0 J w3_7 b3_7 h3_7 := unit_shut u3_7 trivial
theorem a3_8 : Closes C0 J w3_8 b3_8 h3_8 := unit_shut u3_8 ⟨a3_5, a3_6, a3_7, trivial⟩
theorem a3_9 : Closes C0 J w3_9 b3_9 h3_9 := unit_shut u3_9 trivial
theorem a3_10 : Closes C0 J w3_10 b3_10 h3_10 := unit_shut u3_10 ⟨a3_8, a3_9, trivial⟩
theorem a3_11 : Closes C0 J w3_11 b3_11 h3_11 := unit_shut u3_11 trivial
theorem a3_12 : Closes C0 J w3_12 b3_12 h3_12 := unit_shut u3_12 trivial
theorem a3_13 : Closes C0 J w3_13 b3_13 h3_13 := unit_shut u3_13 ⟨a3_12, trivial⟩
theorem a3_14 : Closes C0 J w3_14 b3_14 h3_14 := unit_shut u3_14 ⟨a3_10, a3_11, a3_13, trivial⟩
theorem c3 : (⟨R3, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a3_14
theorem a4_0 : Closes C0 J w4_0 b4_0 h4_0 := unit_shut u4_0 trivial
theorem a4_1 : Closes C0 J w4_1 b4_1 h4_1 := unit_shut u4_1 ⟨a4_0, trivial⟩
theorem c4 : (⟨R4, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a4_1
theorem a5_0 : Closes C0 J w5_0 b5_0 h5_0 := unit_shut u5_0 trivial
theorem c5 : (⟨R5, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a5_0
theorem a6_0 : Closes C0 J w6_0 b6_0 h6_0 := unit_shut u6_0 trivial
theorem a6_1 : Closes C0 J w6_1 b6_1 h6_1 := unit_shut u6_1 ⟨a6_0, trivial⟩
theorem a6_2 : Closes C0 J w6_2 b6_2 h6_2 := unit_shut u6_2 trivial
theorem a6_3 : Closes C0 J w6_3 b6_3 h6_3 := unit_shut u6_3 trivial
theorem a6_4 : Closes C0 J w6_4 b6_4 h6_4 := unit_shut u6_4 trivial
theorem a6_5 : Closes C0 J w6_5 b6_5 h6_5 := unit_shut u6_5 trivial
theorem a6_6 : Closes C0 J w6_6 b6_6 h6_6 := unit_shut u6_6 ⟨a6_1, a6_2, a6_3, a6_4, a6_5, trivial⟩
theorem a6_7 : Closes C0 J w6_7 b6_7 h6_7 := unit_shut u6_7 trivial
theorem a6_8 : Closes C0 J w6_8 b6_8 h6_8 := unit_shut u6_8 trivial
theorem a6_9 : Closes C0 J w6_9 b6_9 h6_9 := unit_shut u6_9 ⟨a6_6, a6_7, a6_8, trivial⟩
theorem a6_10 : Closes C0 J w6_10 b6_10 h6_10 := unit_shut u6_10 trivial
theorem a6_11 : Closes C0 J w6_11 b6_11 h6_11 := unit_shut u6_11 ⟨a6_9, a6_10, trivial⟩
theorem a6_12 : Closes C0 J w6_12 b6_12 h6_12 := unit_shut u6_12 trivial
theorem a6_13 : Closes C0 J w6_13 b6_13 h6_13 := unit_shut u6_13 ⟨a6_11, a6_12, trivial⟩
theorem c6 : (⟨R6, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a6_13
theorem a7_0 : Closes C0 J w7_0 b7_0 h7_0 := unit_shut u7_0 trivial
theorem a7_1 : Closes C0 J w7_1 b7_1 h7_1 := unit_shut u7_1 ⟨a7_0, trivial⟩
theorem c7 : (⟨R7, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a7_1
theorem a8_0 : Closes C0 J w8_0 b8_0 h8_0 := unit_shut u8_0 trivial
theorem c8 : (⟨R8, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a8_0
theorem a9_0 : Closes C0 J w9_0 b9_0 h9_0 := unit_shut u9_0 trivial
theorem a9_1 : Closes C0 J w9_1 b9_1 h9_1 := unit_shut u9_1 ⟨a9_0, trivial⟩
theorem c9 : (⟨R9, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a9_1
theorem a10_0 : Closes C0 J w10_0 b10_0 h10_0 := unit_shut u10_0 trivial
theorem c10 : (⟨R10, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a10_0
theorem a11_0 : Closes C0 J w11_0 b11_0 h11_0 := unit_shut u11_0 trivial
theorem c11 : (⟨R11, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a11_0
theorem a12_0 : Closes C0 J w12_0 b12_0 h12_0 := unit_shut u12_0 trivial
theorem c12 : (⟨R12, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a12_0
theorem a13_0 : Closes C0 J w13_0 b13_0 h13_0 := unit_shut u13_0 trivial
theorem c13 : (⟨R13, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a13_0
theorem a14_0 : Closes C0 J w14_0 b14_0 h14_0 := unit_shut u14_0 trivial
theorem c14 : (⟨R14, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a14_0
theorem a15_0 : Closes C0 J w15_0 b15_0 h15_0 := unit_shut u15_0 trivial
theorem c15 : (⟨R15, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a15_0
theorem a16_0 : Closes C0 J w16_0 b16_0 h16_0 := unit_shut u16_0 trivial
theorem c16 : (⟨R16, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a16_0
theorem a17_0 : Closes C0 J w17_0 b17_0 h17_0 := unit_shut u17_0 trivial
theorem c17 : (⟨R17, C0⟩ : Stage).Closed J N := closed_shut (encR_ok e0 rfl (by decide +kernel)) h28 a17_0
def Q0 : List (List ℕ) := [R0, R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12, R13, R14, R15, R16, R17]
theorem q0 : Shuts J N C0 Q0 := .cons c0 (.cons c1 (.cons c2 (.cons c3 (.cons c4 (.cons c5 (.cons c6 (.cons c7 (.cons c8 (.cons c9 (.cons c10 (.cons c11 (.cons c12 (.cons c13 (.cons c14 (.cons c15 (.cons c16 (.cons c17 (.nil))))))))))))))))))
theorem search : Search J C00 N :=
  roots_ok (rh := 4) (R := Q0) tabOk_C00 (q0)
    (by decide +kernel) (by norm_num) (by norm_num) (by decide)
/-- **The hull of a minimizer of this class is one of the hulls of the list.** -/
theorem among (h07 : Known) : Among HH nH 3 0 := search_zero h07 search good rfl rfl (none9 h07)

end T28.Gen.C30
#print axioms T28.Gen.C30.among
