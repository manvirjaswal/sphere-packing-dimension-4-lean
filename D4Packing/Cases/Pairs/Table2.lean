/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Cases.Pairs.Table2Defs

/-!
# The first 24 slices of Table 2

The first 24 slices' data in `D4Packing.StatementDefs` satisfy the bounds used in
Lemma 6.7 (a).
-/

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

theorem good241_1 : Good241 s241_1 := by
  unfold Good241 s241_1; dsimp only
  norm_num [min_def]

theorem good241_2 : Good241 s241_2 := by
  unfold Good241 s241_2; dsimp only
  norm_num [min_def]

theorem good241_3 : Good241 s241_3 := by
  unfold Good241 s241_3; dsimp only
  norm_num [min_def]

theorem good241_4 : Good241 s241_4 := by
  unfold Good241 s241_4; dsimp only
  norm_num [min_def]

theorem good241_5 : Good241 s241_5 := by
  unfold Good241 s241_5; dsimp only
  norm_num [min_def]

theorem good241_6 : Good241 s241_6 := by
  unfold Good241 s241_6; dsimp only
  norm_num [min_def]

theorem good241_7 : Good241 s241_7 := by
  unfold Good241 s241_7; dsimp only
  norm_num [min_def]

theorem good241_8 : Good241 s241_8 := by
  unfold Good241 s241_8; dsimp only
  norm_num [min_def]

theorem good241_9 : Good241 s241_9 := by
  unfold Good241 s241_9; dsimp only
  norm_num [min_def]

theorem good241_10 : Good241 s241_10 := by
  unfold Good241 s241_10; dsimp only
  norm_num [min_def]

theorem good241_11 : Good241 s241_11 := by
  unfold Good241 s241_11; dsimp only
  norm_num [min_def]

theorem good241_12 : Good241 s241_12 := by
  unfold Good241 s241_12; dsimp only
  norm_num [min_def]

theorem good241_13 : Good241 s241_13 := by
  unfold Good241 s241_13; dsimp only
  norm_num [min_def]

theorem good241_14 : Good241 s241_14 := by
  unfold Good241 s241_14; dsimp only
  norm_num [min_def]

theorem good241_15 : Good241 s241_15 := by
  unfold Good241 s241_15; dsimp only
  norm_num [min_def]

theorem good241_16 : Good241 s241_16 := by
  unfold Good241 s241_16; dsimp only
  norm_num [min_def]

theorem good241_17 : Good241 s241_17 := by
  unfold Good241 s241_17; dsimp only
  norm_num [min_def]

theorem good241_18 : Good241 s241_18 := by
  unfold Good241 s241_18; dsimp only
  norm_num [min_def]

theorem good241_19 : Good241 s241_19 := by
  unfold Good241 s241_19; dsimp only
  norm_num [min_def]

theorem good241_20 : Good241 s241_20 := by
  unfold Good241 s241_20; dsimp only
  norm_num [min_def]

theorem good241_21 : Good241 s241_21 := by
  unfold Good241 s241_21; dsimp only
  norm_num [min_def]

theorem good241_22 : Good241 s241_22 := by
  unfold Good241 s241_22; dsimp only
  norm_num [min_def]

theorem good241_23 : Good241 s241_23 := by
  unfold Good241 s241_23; dsimp only
  norm_num [min_def]

theorem good241_24 : Good241 s241_24 := by
  unfold Good241 s241_24; dsimp only
  norm_num [min_def]

theorem good241_all : ∀ e ∈ tab241, Good241 e := by
  simp only [tab241, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨good241_1, good241_2, good241_3, good241_4, good241_5, good241_6, good241_7, good241_8, good241_9, good241_10, good241_11, good241_12, good241_13, good241_14, good241_15, good241_16, good241_17, good241_18, good241_19, good241_20, good241_21, good241_22, good241_23, good241_24⟩

end D4Packing.CasePairs
