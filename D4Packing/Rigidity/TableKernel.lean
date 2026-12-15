/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Rigidity.TableChecks

/-!
# Kernel reductions on the rigidity tables

One theorem per check, each a single kernel reduction (`decide +kernel`) on the tables of
`D4Packing.Rigidity.Data`: the shapes of the tables, the positivity of the squared norms `dl`, the
doubled eigenvalues `lam2l`, and for each row `k < 96` the orthogonality of the basis `Bl`
(`gramB_k`), the identity `ABl = 4M Bl` (`applyAB_k`) and the orthogonality of `ABl` (`gramAB_k`).
-/

namespace D4Packing.Rigidity

theorem shapeB : shapeOK Bl 96 24 4 = true := by decide +kernel
theorem shapeAB : shapeOK ABl 96 24 24 = true := by decide +kernel
theorem gramB_0 : gramRow Bl dl 96 0 = true := by decide +kernel
theorem gramB_1 : gramRow Bl dl 96 1 = true := by decide +kernel
theorem gramB_2 : gramRow Bl dl 96 2 = true := by decide +kernel
theorem gramB_3 : gramRow Bl dl 96 3 = true := by decide +kernel
theorem gramB_4 : gramRow Bl dl 96 4 = true := by decide +kernel
theorem gramB_5 : gramRow Bl dl 96 5 = true := by decide +kernel
theorem gramB_6 : gramRow Bl dl 96 6 = true := by decide +kernel
theorem gramB_7 : gramRow Bl dl 96 7 = true := by decide +kernel
theorem gramB_8 : gramRow Bl dl 96 8 = true := by decide +kernel
theorem gramB_9 : gramRow Bl dl 96 9 = true := by decide +kernel
theorem gramB_10 : gramRow Bl dl 96 10 = true := by decide +kernel
theorem gramB_11 : gramRow Bl dl 96 11 = true := by decide +kernel
theorem gramB_12 : gramRow Bl dl 96 12 = true := by decide +kernel
theorem gramB_13 : gramRow Bl dl 96 13 = true := by decide +kernel
theorem gramB_14 : gramRow Bl dl 96 14 = true := by decide +kernel
theorem gramB_15 : gramRow Bl dl 96 15 = true := by decide +kernel
theorem gramB_16 : gramRow Bl dl 96 16 = true := by decide +kernel
theorem gramB_17 : gramRow Bl dl 96 17 = true := by decide +kernel
theorem gramB_18 : gramRow Bl dl 96 18 = true := by decide +kernel
theorem gramB_19 : gramRow Bl dl 96 19 = true := by decide +kernel
theorem gramB_20 : gramRow Bl dl 96 20 = true := by decide +kernel
theorem gramB_21 : gramRow Bl dl 96 21 = true := by decide +kernel
theorem gramB_22 : gramRow Bl dl 96 22 = true := by decide +kernel
theorem gramB_23 : gramRow Bl dl 96 23 = true := by decide +kernel
theorem gramB_24 : gramRow Bl dl 96 24 = true := by decide +kernel
theorem gramB_25 : gramRow Bl dl 96 25 = true := by decide +kernel
theorem gramB_26 : gramRow Bl dl 96 26 = true := by decide +kernel
theorem gramB_27 : gramRow Bl dl 96 27 = true := by decide +kernel
theorem gramB_28 : gramRow Bl dl 96 28 = true := by decide +kernel
theorem gramB_29 : gramRow Bl dl 96 29 = true := by decide +kernel
theorem gramB_30 : gramRow Bl dl 96 30 = true := by decide +kernel
theorem gramB_31 : gramRow Bl dl 96 31 = true := by decide +kernel
theorem gramB_32 : gramRow Bl dl 96 32 = true := by decide +kernel
theorem gramB_33 : gramRow Bl dl 96 33 = true := by decide +kernel
theorem gramB_34 : gramRow Bl dl 96 34 = true := by decide +kernel
theorem gramB_35 : gramRow Bl dl 96 35 = true := by decide +kernel
theorem gramB_36 : gramRow Bl dl 96 36 = true := by decide +kernel
theorem gramB_37 : gramRow Bl dl 96 37 = true := by decide +kernel
theorem gramB_38 : gramRow Bl dl 96 38 = true := by decide +kernel
theorem gramB_39 : gramRow Bl dl 96 39 = true := by decide +kernel
theorem gramB_40 : gramRow Bl dl 96 40 = true := by decide +kernel
theorem gramB_41 : gramRow Bl dl 96 41 = true := by decide +kernel
theorem gramB_42 : gramRow Bl dl 96 42 = true := by decide +kernel
theorem gramB_43 : gramRow Bl dl 96 43 = true := by decide +kernel
theorem gramB_44 : gramRow Bl dl 96 44 = true := by decide +kernel
theorem gramB_45 : gramRow Bl dl 96 45 = true := by decide +kernel
theorem gramB_46 : gramRow Bl dl 96 46 = true := by decide +kernel
theorem gramB_47 : gramRow Bl dl 96 47 = true := by decide +kernel
theorem gramB_48 : gramRow Bl dl 96 48 = true := by decide +kernel
theorem gramB_49 : gramRow Bl dl 96 49 = true := by decide +kernel
theorem gramB_50 : gramRow Bl dl 96 50 = true := by decide +kernel
theorem gramB_51 : gramRow Bl dl 96 51 = true := by decide +kernel
theorem gramB_52 : gramRow Bl dl 96 52 = true := by decide +kernel
theorem gramB_53 : gramRow Bl dl 96 53 = true := by decide +kernel
theorem gramB_54 : gramRow Bl dl 96 54 = true := by decide +kernel
theorem gramB_55 : gramRow Bl dl 96 55 = true := by decide +kernel
theorem gramB_56 : gramRow Bl dl 96 56 = true := by decide +kernel
theorem gramB_57 : gramRow Bl dl 96 57 = true := by decide +kernel
theorem gramB_58 : gramRow Bl dl 96 58 = true := by decide +kernel
theorem gramB_59 : gramRow Bl dl 96 59 = true := by decide +kernel
theorem gramB_60 : gramRow Bl dl 96 60 = true := by decide +kernel
theorem gramB_61 : gramRow Bl dl 96 61 = true := by decide +kernel
theorem gramB_62 : gramRow Bl dl 96 62 = true := by decide +kernel
theorem gramB_63 : gramRow Bl dl 96 63 = true := by decide +kernel
theorem gramB_64 : gramRow Bl dl 96 64 = true := by decide +kernel
theorem gramB_65 : gramRow Bl dl 96 65 = true := by decide +kernel
theorem gramB_66 : gramRow Bl dl 96 66 = true := by decide +kernel
theorem gramB_67 : gramRow Bl dl 96 67 = true := by decide +kernel
theorem gramB_68 : gramRow Bl dl 96 68 = true := by decide +kernel
theorem gramB_69 : gramRow Bl dl 96 69 = true := by decide +kernel
theorem gramB_70 : gramRow Bl dl 96 70 = true := by decide +kernel
theorem gramB_71 : gramRow Bl dl 96 71 = true := by decide +kernel
theorem gramB_72 : gramRow Bl dl 96 72 = true := by decide +kernel
theorem gramB_73 : gramRow Bl dl 96 73 = true := by decide +kernel
theorem gramB_74 : gramRow Bl dl 96 74 = true := by decide +kernel
theorem gramB_75 : gramRow Bl dl 96 75 = true := by decide +kernel
theorem gramB_76 : gramRow Bl dl 96 76 = true := by decide +kernel
theorem gramB_77 : gramRow Bl dl 96 77 = true := by decide +kernel
theorem gramB_78 : gramRow Bl dl 96 78 = true := by decide +kernel
theorem gramB_79 : gramRow Bl dl 96 79 = true := by decide +kernel
theorem gramB_80 : gramRow Bl dl 96 80 = true := by decide +kernel
theorem gramB_81 : gramRow Bl dl 96 81 = true := by decide +kernel
theorem gramB_82 : gramRow Bl dl 96 82 = true := by decide +kernel
theorem gramB_83 : gramRow Bl dl 96 83 = true := by decide +kernel
theorem gramB_84 : gramRow Bl dl 96 84 = true := by decide +kernel
theorem gramB_85 : gramRow Bl dl 96 85 = true := by decide +kernel
theorem gramB_86 : gramRow Bl dl 96 86 = true := by decide +kernel
theorem gramB_87 : gramRow Bl dl 96 87 = true := by decide +kernel
theorem gramB_88 : gramRow Bl dl 96 88 = true := by decide +kernel
theorem gramB_89 : gramRow Bl dl 96 89 = true := by decide +kernel
theorem gramB_90 : gramRow Bl dl 96 90 = true := by decide +kernel
theorem gramB_91 : gramRow Bl dl 96 91 = true := by decide +kernel
theorem gramB_92 : gramRow Bl dl 96 92 = true := by decide +kernel
theorem gramB_93 : gramRow Bl dl 96 93 = true := by decide +kernel
theorem gramB_94 : gramRow Bl dl 96 94 = true := by decide +kernel
theorem gramB_95 : gramRow Bl dl 96 95 = true := by decide +kernel
theorem applyAB_0 : applyRow 0 = true := by decide +kernel
theorem applyAB_1 : applyRow 1 = true := by decide +kernel
theorem applyAB_2 : applyRow 2 = true := by decide +kernel
theorem applyAB_3 : applyRow 3 = true := by decide +kernel
theorem applyAB_4 : applyRow 4 = true := by decide +kernel
theorem applyAB_5 : applyRow 5 = true := by decide +kernel
theorem applyAB_6 : applyRow 6 = true := by decide +kernel
theorem applyAB_7 : applyRow 7 = true := by decide +kernel
theorem applyAB_8 : applyRow 8 = true := by decide +kernel
theorem applyAB_9 : applyRow 9 = true := by decide +kernel
theorem applyAB_10 : applyRow 10 = true := by decide +kernel
theorem applyAB_11 : applyRow 11 = true := by decide +kernel
theorem applyAB_12 : applyRow 12 = true := by decide +kernel
theorem applyAB_13 : applyRow 13 = true := by decide +kernel
theorem applyAB_14 : applyRow 14 = true := by decide +kernel
theorem applyAB_15 : applyRow 15 = true := by decide +kernel
theorem applyAB_16 : applyRow 16 = true := by decide +kernel
theorem applyAB_17 : applyRow 17 = true := by decide +kernel
theorem applyAB_18 : applyRow 18 = true := by decide +kernel
theorem applyAB_19 : applyRow 19 = true := by decide +kernel
theorem applyAB_20 : applyRow 20 = true := by decide +kernel
theorem applyAB_21 : applyRow 21 = true := by decide +kernel
theorem applyAB_22 : applyRow 22 = true := by decide +kernel
theorem applyAB_23 : applyRow 23 = true := by decide +kernel
theorem applyAB_24 : applyRow 24 = true := by decide +kernel
theorem applyAB_25 : applyRow 25 = true := by decide +kernel
theorem applyAB_26 : applyRow 26 = true := by decide +kernel
theorem applyAB_27 : applyRow 27 = true := by decide +kernel
theorem applyAB_28 : applyRow 28 = true := by decide +kernel
theorem applyAB_29 : applyRow 29 = true := by decide +kernel
theorem applyAB_30 : applyRow 30 = true := by decide +kernel
theorem applyAB_31 : applyRow 31 = true := by decide +kernel
theorem applyAB_32 : applyRow 32 = true := by decide +kernel
theorem applyAB_33 : applyRow 33 = true := by decide +kernel
theorem applyAB_34 : applyRow 34 = true := by decide +kernel
theorem applyAB_35 : applyRow 35 = true := by decide +kernel
theorem applyAB_36 : applyRow 36 = true := by decide +kernel
theorem applyAB_37 : applyRow 37 = true := by decide +kernel
theorem applyAB_38 : applyRow 38 = true := by decide +kernel
theorem applyAB_39 : applyRow 39 = true := by decide +kernel
theorem applyAB_40 : applyRow 40 = true := by decide +kernel
theorem applyAB_41 : applyRow 41 = true := by decide +kernel
theorem applyAB_42 : applyRow 42 = true := by decide +kernel
theorem applyAB_43 : applyRow 43 = true := by decide +kernel
theorem applyAB_44 : applyRow 44 = true := by decide +kernel
theorem applyAB_45 : applyRow 45 = true := by decide +kernel
theorem applyAB_46 : applyRow 46 = true := by decide +kernel
theorem applyAB_47 : applyRow 47 = true := by decide +kernel
theorem applyAB_48 : applyRow 48 = true := by decide +kernel
theorem applyAB_49 : applyRow 49 = true := by decide +kernel
theorem applyAB_50 : applyRow 50 = true := by decide +kernel
theorem applyAB_51 : applyRow 51 = true := by decide +kernel
theorem applyAB_52 : applyRow 52 = true := by decide +kernel
theorem applyAB_53 : applyRow 53 = true := by decide +kernel
theorem applyAB_54 : applyRow 54 = true := by decide +kernel
theorem applyAB_55 : applyRow 55 = true := by decide +kernel
theorem applyAB_56 : applyRow 56 = true := by decide +kernel
theorem applyAB_57 : applyRow 57 = true := by decide +kernel
theorem applyAB_58 : applyRow 58 = true := by decide +kernel
theorem applyAB_59 : applyRow 59 = true := by decide +kernel
theorem applyAB_60 : applyRow 60 = true := by decide +kernel
theorem applyAB_61 : applyRow 61 = true := by decide +kernel
theorem applyAB_62 : applyRow 62 = true := by decide +kernel
theorem applyAB_63 : applyRow 63 = true := by decide +kernel
theorem applyAB_64 : applyRow 64 = true := by decide +kernel
theorem applyAB_65 : applyRow 65 = true := by decide +kernel
theorem applyAB_66 : applyRow 66 = true := by decide +kernel
theorem applyAB_67 : applyRow 67 = true := by decide +kernel
theorem applyAB_68 : applyRow 68 = true := by decide +kernel
theorem applyAB_69 : applyRow 69 = true := by decide +kernel
theorem applyAB_70 : applyRow 70 = true := by decide +kernel
theorem applyAB_71 : applyRow 71 = true := by decide +kernel
theorem applyAB_72 : applyRow 72 = true := by decide +kernel
theorem applyAB_73 : applyRow 73 = true := by decide +kernel
theorem applyAB_74 : applyRow 74 = true := by decide +kernel
theorem applyAB_75 : applyRow 75 = true := by decide +kernel
theorem applyAB_76 : applyRow 76 = true := by decide +kernel
theorem applyAB_77 : applyRow 77 = true := by decide +kernel
theorem applyAB_78 : applyRow 78 = true := by decide +kernel
theorem applyAB_79 : applyRow 79 = true := by decide +kernel
theorem applyAB_80 : applyRow 80 = true := by decide +kernel
theorem applyAB_81 : applyRow 81 = true := by decide +kernel
theorem applyAB_82 : applyRow 82 = true := by decide +kernel
theorem applyAB_83 : applyRow 83 = true := by decide +kernel
theorem applyAB_84 : applyRow 84 = true := by decide +kernel
theorem applyAB_85 : applyRow 85 = true := by decide +kernel
theorem applyAB_86 : applyRow 86 = true := by decide +kernel
theorem applyAB_87 : applyRow 87 = true := by decide +kernel
theorem applyAB_88 : applyRow 88 = true := by decide +kernel
theorem applyAB_89 : applyRow 89 = true := by decide +kernel
theorem applyAB_90 : applyRow 90 = true := by decide +kernel
theorem applyAB_91 : applyRow 91 = true := by decide +kernel
theorem applyAB_92 : applyRow 92 = true := by decide +kernel
theorem applyAB_93 : applyRow 93 = true := by decide +kernel
theorem applyAB_94 : applyRow 94 = true := by decide +kernel
theorem applyAB_95 : applyRow 95 = true := by decide +kernel
theorem gramAB_0 : gramRow ABl gl 96 0 = true := by decide +kernel
theorem gramAB_1 : gramRow ABl gl 96 1 = true := by decide +kernel
theorem gramAB_2 : gramRow ABl gl 96 2 = true := by decide +kernel
theorem gramAB_3 : gramRow ABl gl 96 3 = true := by decide +kernel
theorem gramAB_4 : gramRow ABl gl 96 4 = true := by decide +kernel
theorem gramAB_5 : gramRow ABl gl 96 5 = true := by decide +kernel
theorem gramAB_6 : gramRow ABl gl 96 6 = true := by decide +kernel
theorem gramAB_7 : gramRow ABl gl 96 7 = true := by decide +kernel
theorem gramAB_8 : gramRow ABl gl 96 8 = true := by decide +kernel
theorem gramAB_9 : gramRow ABl gl 96 9 = true := by decide +kernel
theorem gramAB_10 : gramRow ABl gl 96 10 = true := by decide +kernel
theorem gramAB_11 : gramRow ABl gl 96 11 = true := by decide +kernel
theorem gramAB_12 : gramRow ABl gl 96 12 = true := by decide +kernel
theorem gramAB_13 : gramRow ABl gl 96 13 = true := by decide +kernel
theorem gramAB_14 : gramRow ABl gl 96 14 = true := by decide +kernel
theorem gramAB_15 : gramRow ABl gl 96 15 = true := by decide +kernel
theorem gramAB_16 : gramRow ABl gl 96 16 = true := by decide +kernel
theorem gramAB_17 : gramRow ABl gl 96 17 = true := by decide +kernel
theorem gramAB_18 : gramRow ABl gl 96 18 = true := by decide +kernel
theorem gramAB_19 : gramRow ABl gl 96 19 = true := by decide +kernel
theorem gramAB_20 : gramRow ABl gl 96 20 = true := by decide +kernel
theorem gramAB_21 : gramRow ABl gl 96 21 = true := by decide +kernel
theorem gramAB_22 : gramRow ABl gl 96 22 = true := by decide +kernel
theorem gramAB_23 : gramRow ABl gl 96 23 = true := by decide +kernel
theorem gramAB_24 : gramRow ABl gl 96 24 = true := by decide +kernel
theorem gramAB_25 : gramRow ABl gl 96 25 = true := by decide +kernel
theorem gramAB_26 : gramRow ABl gl 96 26 = true := by decide +kernel
theorem gramAB_27 : gramRow ABl gl 96 27 = true := by decide +kernel
theorem gramAB_28 : gramRow ABl gl 96 28 = true := by decide +kernel
theorem gramAB_29 : gramRow ABl gl 96 29 = true := by decide +kernel
theorem gramAB_30 : gramRow ABl gl 96 30 = true := by decide +kernel
theorem gramAB_31 : gramRow ABl gl 96 31 = true := by decide +kernel
theorem gramAB_32 : gramRow ABl gl 96 32 = true := by decide +kernel
theorem gramAB_33 : gramRow ABl gl 96 33 = true := by decide +kernel
theorem gramAB_34 : gramRow ABl gl 96 34 = true := by decide +kernel
theorem gramAB_35 : gramRow ABl gl 96 35 = true := by decide +kernel
theorem gramAB_36 : gramRow ABl gl 96 36 = true := by decide +kernel
theorem gramAB_37 : gramRow ABl gl 96 37 = true := by decide +kernel
theorem gramAB_38 : gramRow ABl gl 96 38 = true := by decide +kernel
theorem gramAB_39 : gramRow ABl gl 96 39 = true := by decide +kernel
theorem gramAB_40 : gramRow ABl gl 96 40 = true := by decide +kernel
theorem gramAB_41 : gramRow ABl gl 96 41 = true := by decide +kernel
theorem gramAB_42 : gramRow ABl gl 96 42 = true := by decide +kernel
theorem gramAB_43 : gramRow ABl gl 96 43 = true := by decide +kernel
theorem gramAB_44 : gramRow ABl gl 96 44 = true := by decide +kernel
theorem gramAB_45 : gramRow ABl gl 96 45 = true := by decide +kernel
theorem gramAB_46 : gramRow ABl gl 96 46 = true := by decide +kernel
theorem gramAB_47 : gramRow ABl gl 96 47 = true := by decide +kernel
theorem gramAB_48 : gramRow ABl gl 96 48 = true := by decide +kernel
theorem gramAB_49 : gramRow ABl gl 96 49 = true := by decide +kernel
theorem gramAB_50 : gramRow ABl gl 96 50 = true := by decide +kernel
theorem gramAB_51 : gramRow ABl gl 96 51 = true := by decide +kernel
theorem gramAB_52 : gramRow ABl gl 96 52 = true := by decide +kernel
theorem gramAB_53 : gramRow ABl gl 96 53 = true := by decide +kernel
theorem gramAB_54 : gramRow ABl gl 96 54 = true := by decide +kernel
theorem gramAB_55 : gramRow ABl gl 96 55 = true := by decide +kernel
theorem gramAB_56 : gramRow ABl gl 96 56 = true := by decide +kernel
theorem gramAB_57 : gramRow ABl gl 96 57 = true := by decide +kernel
theorem gramAB_58 : gramRow ABl gl 96 58 = true := by decide +kernel
theorem gramAB_59 : gramRow ABl gl 96 59 = true := by decide +kernel
theorem gramAB_60 : gramRow ABl gl 96 60 = true := by decide +kernel
theorem gramAB_61 : gramRow ABl gl 96 61 = true := by decide +kernel
theorem gramAB_62 : gramRow ABl gl 96 62 = true := by decide +kernel
theorem gramAB_63 : gramRow ABl gl 96 63 = true := by decide +kernel
theorem gramAB_64 : gramRow ABl gl 96 64 = true := by decide +kernel
theorem gramAB_65 : gramRow ABl gl 96 65 = true := by decide +kernel
theorem gramAB_66 : gramRow ABl gl 96 66 = true := by decide +kernel
theorem gramAB_67 : gramRow ABl gl 96 67 = true := by decide +kernel
theorem gramAB_68 : gramRow ABl gl 96 68 = true := by decide +kernel
theorem gramAB_69 : gramRow ABl gl 96 69 = true := by decide +kernel
theorem gramAB_70 : gramRow ABl gl 96 70 = true := by decide +kernel
theorem gramAB_71 : gramRow ABl gl 96 71 = true := by decide +kernel
theorem gramAB_72 : gramRow ABl gl 96 72 = true := by decide +kernel
theorem gramAB_73 : gramRow ABl gl 96 73 = true := by decide +kernel
theorem gramAB_74 : gramRow ABl gl 96 74 = true := by decide +kernel
theorem gramAB_75 : gramRow ABl gl 96 75 = true := by decide +kernel
theorem gramAB_76 : gramRow ABl gl 96 76 = true := by decide +kernel
theorem gramAB_77 : gramRow ABl gl 96 77 = true := by decide +kernel
theorem gramAB_78 : gramRow ABl gl 96 78 = true := by decide +kernel
theorem gramAB_79 : gramRow ABl gl 96 79 = true := by decide +kernel
theorem gramAB_80 : gramRow ABl gl 96 80 = true := by decide +kernel
theorem gramAB_81 : gramRow ABl gl 96 81 = true := by decide +kernel
theorem gramAB_82 : gramRow ABl gl 96 82 = true := by decide +kernel
theorem gramAB_83 : gramRow ABl gl 96 83 = true := by decide +kernel
theorem gramAB_84 : gramRow ABl gl 96 84 = true := by decide +kernel
theorem gramAB_85 : gramRow ABl gl 96 85 = true := by decide +kernel
theorem gramAB_86 : gramRow ABl gl 96 86 = true := by decide +kernel
theorem gramAB_87 : gramRow ABl gl 96 87 = true := by decide +kernel
theorem gramAB_88 : gramRow ABl gl 96 88 = true := by decide +kernel
theorem gramAB_89 : gramRow ABl gl 96 89 = true := by decide +kernel
theorem gramAB_90 : gramRow ABl gl 96 90 = true := by decide +kernel
theorem gramAB_91 : gramRow ABl gl 96 91 = true := by decide +kernel
theorem gramAB_92 : gramRow ABl gl 96 92 = true := by decide +kernel
theorem gramAB_93 : gramRow ABl gl 96 93 = true := by decide +kernel
theorem gramAB_94 : gramRow ABl gl 96 94 = true := by decide +kernel
theorem gramAB_95 : gramRow ABl gl 96 95 = true := by decide +kernel

end D4Packing.Rigidity
