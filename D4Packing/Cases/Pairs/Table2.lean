/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.Table2Defs

/-!
# Table 2 up to `R = 2.385`

The constants of the first 24 slices of Table 2 and the hypotheses of Lemma 6.5 for each, used by
Lemma 6.7 (a); the file is written by a program.
-/

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

/-- Slice 1 of Table 2: `[ℓ, R] = [2.115246, 2.135]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 2`. -/
noncomputable def s241_1 : Slice241 := ⟨(2.115246 : ℝ), (2.135 : ℝ), (0.236416 : ℝ), (0.487494 : ℝ), (0.059104 : ℝ), (0.048061 : ℝ), 2⟩
/-- Slice 2 of Table 2: `[ℓ, R] = [2.135, 2.15]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 1`. -/
noncomputable def s241_2 : Slice241 := ⟨(2.135 : ℝ), (2.15 : ℝ), (0.218954 : ℝ), (0.52637 : ℝ), (0.054739 : ℝ), (0.043427 : ℝ), 1⟩
/-- Slice 3 of Table 2: `[ℓ, R] = [2.15, 2.17]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 1`. -/
noncomputable def s241_3 : Slice241 := ⟨(2.15 : ℝ), (2.17 : ℝ), (0.20614 : ℝ), (0.55909 : ℝ), (0.051535 : ℝ), (0.039539 : ℝ), 1⟩
/-- Slice 4 of Table 2: `[ℓ, R] = [2.17, 2.185]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 1`. -/
noncomputable def s241_4 : Slice241 := ⟨(2.17 : ℝ), (2.185 : ℝ), (0.189656 : ℝ), (0.607685 : ℝ), (0.047414 : ℝ), (0.035457 : ℝ), 1⟩
/-- Slice 5 of Table 2: `[ℓ, R] = [2.185, 2.2]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 1`. -/
noncomputable def s241_5 : Slice241 := ⟨(2.185 : ℝ), (2.2 : ℝ), (0.177742 : ℝ), (0.648412 : ℝ), (0.044436 : ℝ), (0.032375 : ℝ), 1⟩
/-- Slice 6 of Table 2: `[ℓ, R] = [2.2, 2.215]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 1`. -/
noncomputable def s241_6 : Slice241 := ⟨(2.2 : ℝ), (2.215 : ℝ), (0.166216 : ℝ), (0.693376 : ℝ), (0.041554 : ℝ), (0.029484 : ℝ), 1⟩
/-- Slice 7 of Table 2: `[ℓ, R] = [2.215, 2.23]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 1`. -/
noncomputable def s241_7 : Slice241 := ⟨(2.215 : ℝ), (2.23 : ℝ), (0.152896 : ℝ), (0.753788 : ℝ), (0.038224 : ℝ), (0.026398 : ℝ), 1⟩
/-- Slice 8 of Table 2: `[ℓ, R] = [2.23, 2.24]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 1`. -/
noncomputable def s241_8 : Slice241 := ⟨(2.23 : ℝ), (2.24 : ℝ), (0.14257 : ℝ), (0.808386 : ℝ), (0.035643 : ℝ), (0.024169 : ℝ), 1⟩
/-- Slice 9 of Table 2: `[ℓ, R] = [2.24, 2.25]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 1`. -/
noncomputable def s241_9 : Slice241 := ⟨(2.24 : ℝ), (2.25 : ℝ), (0.137371 : ℝ), (0.838984 : ℝ), (0.034343 : ℝ), (0.02286 : ℝ), 1⟩
/-- Slice 10 of Table 2: `[ℓ, R] = [2.25, 2.26]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 1`. -/
noncomputable def s241_10 : Slice241 := ⟨(2.25 : ℝ), (2.26 : ℝ), (0.12992 : ℝ), (0.887104 : ℝ), (0.03248 : ℝ), (0.021218 : ℝ), 1⟩
/-- Slice 11 of Table 2: `[ℓ, R] = [2.26, 2.27]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 1`. -/
noncomputable def s241_11 : Slice241 := ⟨(2.26 : ℝ), (2.27 : ℝ), (0.123391 : ℝ), (0.934042 : ℝ), (0.030848 : ℝ), (0.019772 : ℝ), 1⟩
/-- Slice 12 of Table 2: `[ℓ, R] = [2.27, 2.28]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 1`. -/
noncomputable def s241_12 : Slice241 := ⟨(2.27 : ℝ), (2.28 : ℝ), (0.117536 : ℝ), (0.980552 : ℝ), (0.029384 : ℝ), (0.018474 : ℝ), 1⟩
/-- Slice 13 of Table 2: `[ℓ, R] = [2.28, 2.292]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 0`. -/
noncomputable def s241_13 : Slice241 := ⟨(2.28 : ℝ), (2.292 : ℝ), (0.110884 : ℝ), (1 : ℝ), (0.027721 : ℝ), (0.017009 : ℝ), 0⟩
/-- Slice 14 of Table 2: `[ℓ, R] = [2.292, 2.303]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 0`. -/
noncomputable def s241_14 : Slice241 := ⟨(2.292 : ℝ), (2.303 : ℝ), (0.102946 : ℝ), (1 : ℝ), (0.025737 : ℝ), (0.015422 : ℝ), 0⟩
/-- Slice 15 of Table 2: `[ℓ, R] = [2.303, 2.313]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 0`. -/
noncomputable def s241_15 : Slice241 := ⟨(2.303 : ℝ), (2.313 : ℝ), (0.095957 : ℝ), (1 : ℝ), (0.02399 : ℝ), (0.014063 : ℝ), 0⟩
/-- Slice 16 of Table 2: `[ℓ, R] = [2.313, 2.322]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 0`. -/
noncomputable def s241_16 : Slice241 := ⟨(2.313 : ℝ), (2.322 : ℝ), (0.089887 : ℝ), (1 : ℝ), (0.022472 : ℝ), (0.012911 : ℝ), 0⟩
/-- Slice 17 of Table 2: `[ℓ, R] = [2.322, 2.332]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 0`. -/
noncomputable def s241_17 : Slice241 := ⟨(2.322 : ℝ), (2.332 : ℝ), (0.08464 : ℝ), (1 : ℝ), (0.02116 : ℝ), (0.011888 : ℝ), 0⟩
/-- Slice 18 of Table 2: `[ℓ, R] = [2.332, 2.342]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 0`. -/
noncomputable def s241_18 : Slice241 := ⟨(2.332 : ℝ), (2.342 : ℝ), (0.079044 : ℝ), (1 : ℝ), (0.019761 : ℝ), (0.010849 : ℝ), 0⟩
/-- Slice 19 of Table 2: `[ℓ, R] = [2.342, 2.35194]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 0`. -/
noncomputable def s241_19 : Slice241 := ⟨(2.342 : ℝ), (2.35194 : ℝ), (0.073628 : ℝ), (1 : ℝ), (0.018407 : ℝ), (0.009872 : ℝ), 0⟩
/-- Slice 20 of Table 2: `[ℓ, R] = [2.35194, 2.361]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 0`. -/
noncomputable def s241_20 : Slice241 := ⟨(2.35194 : ℝ), (2.361 : ℝ), (0.068498 : ℝ), (1 : ℝ), (0.017125 : ℝ), (0.008986 : ℝ), 0⟩
/-- Slice 21 of Table 2: `[ℓ, R] = [2.361, 2.37]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 0`. -/
noncomputable def s241_21 : Slice241 := ⟨(2.361 : ℝ), (2.37 : ℝ), (0.064032 : ℝ), (1 : ℝ), (0.016008 : ℝ), (0.008218 : ℝ), 0⟩
/-- Slice 22 of Table 2: `[ℓ, R] = [2.37, 2.374]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 0`. -/
noncomputable def s241_22 : Slice241 := ⟨(2.37 : ℝ), (2.374 : ℝ), (0.059748 : ℝ), (1 : ℝ), (0.014937 : ℝ), (0.007587 : ℝ), 0⟩
/-- Slice 23 of Table 2: `[ℓ, R] = [2.374, 2.379]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 0`. -/
noncomputable def s241_23 : Slice241 := ⟨(2.374 : ℝ), (2.379 : ℝ), (0.057904 : ℝ), (1 : ℝ), (0.014476 : ℝ), (0.007263 : ℝ), 0⟩
/-- Slice 24 of Table 2: `[ℓ, R] = [2.379, 2.385]`, `d, h, a, b` as printed, `j = ⌊d/M⌋ = 0`. -/
noncomputable def s241_24 : Slice241 := ⟨(2.379 : ℝ), (2.385 : ℝ), (0.055644 : ℝ), (1 : ℝ), (0.013911 : ℝ), (0.006876 : ℝ), 0⟩

/-- The first 24 slices of Table 2. -/
noncomputable def tab241 : List Slice241 := [s241_1, s241_2, s241_3, s241_4, s241_5, s241_6, s241_7, s241_8, s241_9, s241_10, s241_11, s241_12, s241_13, s241_14, s241_15, s241_16, s241_17, s241_18, s241_19, s241_20, s241_21, s241_22, s241_23, s241_24]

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
