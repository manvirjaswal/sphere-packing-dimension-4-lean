/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.FirstSlices

/-!
# Table 2 from `R = 2.398` on, and the part of (26,24) outside Table 4

The constants of the last 15 slices of Table 2 with the hypotheses of Lemma 6.5 for each, used by
Lemma 6.7 (a), and the numbers that close the part of the pair (26,24) outside the slices of Table 4
(Section E.2); the file is written by a program.
-/

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

/-- The hypotheses of Lemma 6.5 for a slice (as `Good241`). -/
def PoleHyp (e : Slice241) : Prop :=
  2 ≤ e.R ∧ e.R ≤ 2.64 ∧ 0 < e.d ∧ 0 < e.h ∧ 0 < e.a ∧ 0 < e.b ∧
    min e.d (2.11525 - 2) ≤ e.h * e.d ∧ 1 ≤ (24 : ℝ) * e.h ∧ e.d / 4 ≤ e.a ∧
    e.d * (1 + (4 - e.R ^ 2) / (2 * (2 + min e.d (2.11525 - 2)))) ≤ 2 * e.R * e.b ∧
    (e.j : ℝ) * 0.11525 < e.d ∧ e.d < ((e.j : ℝ) + 1) * 0.11525 ∧ 2 ≤ e.ℓ ∧ e.ℓ ≤ e.R

/-- **The closing number of the uncovered region**: `jχ(M) + χ(d - jM) - K₁(ℓ) - K₁(max{ℓ, u})`
exceeds `0.00008`. -/
def Close2624 (e : Slice241) (u : ℝ) : Prop :=
  K1 e.ℓ + K1 (max e.ℓ u) + 0.00008 < (e.j : ℝ) * (1 - K1 2.11525) + (1 - K1 (2 + (e.d - (e.j : ℝ) * 0.11525)))

noncomputable def sA_1 : Slice241 := ⟨(2.385 : ℝ), (2.398 : ℝ), (0.053468 : ℝ), (1 : ℝ), (0.013367 : ℝ), (0.006397 : ℝ), 0⟩
noncomputable def sA_2 : Slice241 := ⟨(2.398 : ℝ), (2.41 : ℝ), (0.049332 : ℝ), (1 : ℝ), (0.012333 : ℝ), (0.00572 : ℝ), 0⟩
noncomputable def sA_3 : Slice241 := ⟨(2.41 : ℝ), (2.42 : ℝ), (0.04578 : ℝ), (1 : ℝ), (0.011445 : ℝ), (0.005168 : ℝ), 0⟩
noncomputable def sA_4 : Slice241 := ⟨(2.42 : ℝ), (2.43 : ℝ), (0.043004 : ℝ), (1 : ℝ), (0.010751 : ℝ), (0.004724 : ℝ), 0⟩
noncomputable def sA_5 : Slice241 := ⟨(2.43 : ℝ), (2.44 : ℝ), (0.040396 : ℝ), (1 : ℝ), (0.010099 : ℝ), (0.004315 : ℝ), 0⟩
noncomputable def sA_6 : Slice241 := ⟨(2.44 : ℝ), (2.445 : ℝ), (0.037944 : ℝ), (1 : ℝ), (0.009486 : ℝ), (0.003994 : ℝ), 0⟩
noncomputable def sA_7 : Slice241 := ⟨(2.445 : ℝ), (2.45 : ℝ), (0.036776 : ℝ), (1 : ℝ), (0.009194 : ℝ), (0.003816 : ℝ), 0⟩
noncomputable def sA_8 : Slice241 := ⟨(2.45 : ℝ), (2.455 : ℝ), (0.034516 : ℝ), (1 : ℝ), (0.008629 : ℝ), (0.003528 : ℝ), 0⟩
noncomputable def sA_9 : Slice241 := ⟨(2.455 : ℝ), (2.46 : ℝ), (0.03234 : ℝ), (1 : ℝ), (0.008085 : ℝ), (0.003256 : ℝ), 0⟩
noncomputable def sA_10 : Slice241 := ⟨(2.46 : ℝ), (2.466 : ℝ), (0.030236 : ℝ), (1 : ℝ), (0.007559 : ℝ), (0.002989 : ℝ), 0⟩
noncomputable def sA_11 : Slice241 := ⟨(2.466 : ℝ), (2.47 : ℝ), (0.027844 : ℝ), (1 : ℝ), (0.006961 : ℝ), (0.002717 : ℝ), 0⟩
noncomputable def sA_12 : Slice241 := ⟨(2.47 : ℝ), (2.474 : ℝ), (0.02662 : ℝ), (1 : ℝ), (0.006655 : ℝ), (0.002566 : ℝ), 0⟩
noncomputable def sA_13 : Slice241 := ⟨(2.474 : ℝ), (2.48 : ℝ), (0.024748 : ℝ), (1 : ℝ), (0.006187 : ℝ), (0.00234 : ℝ), 0⟩
noncomputable def sA_14 : Slice241 := ⟨(2.48 : ℝ), (2.484 : ℝ), (0.022596 : ℝ), (1 : ℝ), (0.005649 : ℝ), (0.002109 : ℝ), 0⟩
noncomputable def sA_15 : Slice241 := ⟨(2.484 : ℝ), (2.493552 : ℝ), (0.021168 : ℝ), (1 : ℝ), (0.005292 : ℝ), (0.001916 : ℝ), 0⟩

/-- The last 15 slices of Table 2. -/
noncomputable def tabA : List Slice241 := [sA_1, sA_2, sA_3, sA_4, sA_5, sA_6, sA_7, sA_8, sA_9, sA_10, sA_11, sA_12, sA_13, sA_14, sA_15]

theorem poleA_1 : PoleHyp sA_1 := by
  refine ⟨by norm_num [sA_1], by norm_num [sA_1], by norm_num [sA_1], by norm_num [sA_1], by norm_num [sA_1],
    by norm_num [sA_1], ?_, by norm_num [sA_1], by norm_num [sA_1], ?_, by norm_num [sA_1], by norm_num [sA_1],
    by norm_num [sA_1], by norm_num [sA_1]⟩
  · simp only [sA_1, min_def]; norm_num
  · simp only [sA_1, min_def]; norm_num

theorem poleA_2 : PoleHyp sA_2 := by
  refine ⟨by norm_num [sA_2], by norm_num [sA_2], by norm_num [sA_2], by norm_num [sA_2], by norm_num [sA_2],
    by norm_num [sA_2], ?_, by norm_num [sA_2], by norm_num [sA_2], ?_, by norm_num [sA_2], by norm_num [sA_2],
    by norm_num [sA_2], by norm_num [sA_2]⟩
  · simp only [sA_2, min_def]; norm_num
  · simp only [sA_2, min_def]; norm_num

theorem poleA_3 : PoleHyp sA_3 := by
  refine ⟨by norm_num [sA_3], by norm_num [sA_3], by norm_num [sA_3], by norm_num [sA_3], by norm_num [sA_3],
    by norm_num [sA_3], ?_, by norm_num [sA_3], by norm_num [sA_3], ?_, by norm_num [sA_3], by norm_num [sA_3],
    by norm_num [sA_3], by norm_num [sA_3]⟩
  · simp only [sA_3, min_def]; norm_num
  · simp only [sA_3, min_def]; norm_num

theorem poleA_4 : PoleHyp sA_4 := by
  refine ⟨by norm_num [sA_4], by norm_num [sA_4], by norm_num [sA_4], by norm_num [sA_4], by norm_num [sA_4],
    by norm_num [sA_4], ?_, by norm_num [sA_4], by norm_num [sA_4], ?_, by norm_num [sA_4], by norm_num [sA_4],
    by norm_num [sA_4], by norm_num [sA_4]⟩
  · simp only [sA_4, min_def]; norm_num
  · simp only [sA_4, min_def]; norm_num

theorem poleA_5 : PoleHyp sA_5 := by
  refine ⟨by norm_num [sA_5], by norm_num [sA_5], by norm_num [sA_5], by norm_num [sA_5], by norm_num [sA_5],
    by norm_num [sA_5], ?_, by norm_num [sA_5], by norm_num [sA_5], ?_, by norm_num [sA_5], by norm_num [sA_5],
    by norm_num [sA_5], by norm_num [sA_5]⟩
  · simp only [sA_5, min_def]; norm_num
  · simp only [sA_5, min_def]; norm_num

theorem poleA_6 : PoleHyp sA_6 := by
  refine ⟨by norm_num [sA_6], by norm_num [sA_6], by norm_num [sA_6], by norm_num [sA_6], by norm_num [sA_6],
    by norm_num [sA_6], ?_, by norm_num [sA_6], by norm_num [sA_6], ?_, by norm_num [sA_6], by norm_num [sA_6],
    by norm_num [sA_6], by norm_num [sA_6]⟩
  · simp only [sA_6, min_def]; norm_num
  · simp only [sA_6, min_def]; norm_num

theorem poleA_7 : PoleHyp sA_7 := by
  refine ⟨by norm_num [sA_7], by norm_num [sA_7], by norm_num [sA_7], by norm_num [sA_7], by norm_num [sA_7],
    by norm_num [sA_7], ?_, by norm_num [sA_7], by norm_num [sA_7], ?_, by norm_num [sA_7], by norm_num [sA_7],
    by norm_num [sA_7], by norm_num [sA_7]⟩
  · simp only [sA_7, min_def]; norm_num
  · simp only [sA_7, min_def]; norm_num

theorem poleA_8 : PoleHyp sA_8 := by
  refine ⟨by norm_num [sA_8], by norm_num [sA_8], by norm_num [sA_8], by norm_num [sA_8], by norm_num [sA_8],
    by norm_num [sA_8], ?_, by norm_num [sA_8], by norm_num [sA_8], ?_, by norm_num [sA_8], by norm_num [sA_8],
    by norm_num [sA_8], by norm_num [sA_8]⟩
  · simp only [sA_8, min_def]; norm_num
  · simp only [sA_8, min_def]; norm_num

theorem poleA_9 : PoleHyp sA_9 := by
  refine ⟨by norm_num [sA_9], by norm_num [sA_9], by norm_num [sA_9], by norm_num [sA_9], by norm_num [sA_9],
    by norm_num [sA_9], ?_, by norm_num [sA_9], by norm_num [sA_9], ?_, by norm_num [sA_9], by norm_num [sA_9],
    by norm_num [sA_9], by norm_num [sA_9]⟩
  · simp only [sA_9, min_def]; norm_num
  · simp only [sA_9, min_def]; norm_num

theorem poleA_10 : PoleHyp sA_10 := by
  refine ⟨by norm_num [sA_10], by norm_num [sA_10], by norm_num [sA_10], by norm_num [sA_10], by norm_num [sA_10],
    by norm_num [sA_10], ?_, by norm_num [sA_10], by norm_num [sA_10], ?_, by norm_num [sA_10], by norm_num [sA_10],
    by norm_num [sA_10], by norm_num [sA_10]⟩
  · simp only [sA_10, min_def]; norm_num
  · simp only [sA_10, min_def]; norm_num

theorem poleA_11 : PoleHyp sA_11 := by
  refine ⟨by norm_num [sA_11], by norm_num [sA_11], by norm_num [sA_11], by norm_num [sA_11], by norm_num [sA_11],
    by norm_num [sA_11], ?_, by norm_num [sA_11], by norm_num [sA_11], ?_, by norm_num [sA_11], by norm_num [sA_11],
    by norm_num [sA_11], by norm_num [sA_11]⟩
  · simp only [sA_11, min_def]; norm_num
  · simp only [sA_11, min_def]; norm_num

theorem poleA_12 : PoleHyp sA_12 := by
  refine ⟨by norm_num [sA_12], by norm_num [sA_12], by norm_num [sA_12], by norm_num [sA_12], by norm_num [sA_12],
    by norm_num [sA_12], ?_, by norm_num [sA_12], by norm_num [sA_12], ?_, by norm_num [sA_12], by norm_num [sA_12],
    by norm_num [sA_12], by norm_num [sA_12]⟩
  · simp only [sA_12, min_def]; norm_num
  · simp only [sA_12, min_def]; norm_num

theorem poleA_13 : PoleHyp sA_13 := by
  refine ⟨by norm_num [sA_13], by norm_num [sA_13], by norm_num [sA_13], by norm_num [sA_13], by norm_num [sA_13],
    by norm_num [sA_13], ?_, by norm_num [sA_13], by norm_num [sA_13], ?_, by norm_num [sA_13], by norm_num [sA_13],
    by norm_num [sA_13], by norm_num [sA_13]⟩
  · simp only [sA_13, min_def]; norm_num
  · simp only [sA_13, min_def]; norm_num

theorem poleA_14 : PoleHyp sA_14 := by
  refine ⟨by norm_num [sA_14], by norm_num [sA_14], by norm_num [sA_14], by norm_num [sA_14], by norm_num [sA_14],
    by norm_num [sA_14], ?_, by norm_num [sA_14], by norm_num [sA_14], ?_, by norm_num [sA_14], by norm_num [sA_14],
    by norm_num [sA_14], by norm_num [sA_14]⟩
  · simp only [sA_14, min_def]; norm_num
  · simp only [sA_14, min_def]; norm_num

theorem poleA_15 : PoleHyp sA_15 := by
  refine ⟨by norm_num [sA_15], by norm_num [sA_15], by norm_num [sA_15], by norm_num [sA_15], by norm_num [sA_15],
    by norm_num [sA_15], ?_, by norm_num [sA_15], by norm_num [sA_15], ?_, by norm_num [sA_15], by norm_num [sA_15],
    by norm_num [sA_15], by norm_num [sA_15]⟩
  · simp only [sA_15, min_def]; norm_num
  · simp only [sA_15, min_def]; norm_num

theorem close_s241_1 : Close2624 s241_1 (2.42 : ℝ) := by
  simp only [Close2624, s241_1, max_def]
  norm_num
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

theorem close_s241_2 : Close2624 s241_2 (2.42 : ℝ) := by
  simp only [Close2624, s241_2, max_def]
  norm_num
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

theorem close_s241_3 : Close2624 s241_3 (2.42 : ℝ) := by
  simp only [Close2624, s241_3, max_def]
  norm_num
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

theorem close_s241_4 : Close2624 s241_4 (2.42 : ℝ) := by
  simp only [Close2624, s241_4, max_def]
  norm_num
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

theorem close_s241_5 : Close2624 s241_5 (2.42 : ℝ) := by
  simp only [Close2624, s241_5, max_def]
  norm_num
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

theorem close_s241_6 : Close2624 s241_6 (2.42 : ℝ) := by
  simp only [Close2624, s241_6, max_def]
  norm_num
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

theorem close_s241_7 : Close2624 s241_7 (2.42 : ℝ) := by
  simp only [Close2624, s241_7, max_def]
  norm_num
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

theorem close_s241_8 : Close2624 s241_8 (2.42 : ℝ) := by
  simp only [Close2624, s241_8, max_def]
  norm_num
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

theorem close_s241_9 : Close2624 s241_9 (2.42 : ℝ) := by
  simp only [Close2624, s241_9, max_def]
  norm_num
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

theorem close_s241_10 : Close2624 s241_10 (2.43 : ℝ) := by
  simp only [Close2624, s241_10, max_def]
  norm_num
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

theorem close_s241_11 : Close2624 s241_11 (2.43 : ℝ) := by
  simp only [Close2624, s241_11, max_def]
  norm_num
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

theorem close_s241_12 : Close2624 s241_12 (2.43 : ℝ) := by
  simp only [Close2624, s241_12, max_def]
  norm_num
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

theorem close_s241_13 : Close2624 s241_13 (2.43 : ℝ) := by
  simp only [Close2624, s241_13, max_def]
  norm_num
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

theorem close_s241_14 : Close2624 s241_14 (2.43 : ℝ) := by
  simp only [Close2624, s241_14, max_def]
  norm_num
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

theorem close_s241_15 : Close2624 s241_15 (2.43 : ℝ) := by
  simp only [Close2624, s241_15, max_def]
  norm_num
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

theorem close_s241_16 : Close2624 s241_16 (2.43 : ℝ) := by
  simp only [Close2624, s241_16, max_def]
  norm_num
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

theorem close_s241_17 : Close2624 s241_17 (2.43 : ℝ) := by
  simp only [Close2624, s241_17, max_def]
  norm_num
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

theorem close_s241_18 : Close2624 s241_18 (2.43 : ℝ) := by
  simp only [Close2624, s241_18, max_def]
  norm_num
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

theorem close_s241_19 : Close2624 s241_19 (2.43 : ℝ) := by
  simp only [Close2624, s241_19, max_def]
  norm_num
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

theorem close_s241_20 : Close2624 s241_20 (2.44 : ℝ) := by
  simp only [Close2624, s241_20, max_def]
  norm_num
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

theorem close_s241_21 : Close2624 s241_21 (2.44 : ℝ) := by
  simp only [Close2624, s241_21, max_def]
  norm_num
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

theorem close_s241_22 : Close2624 s241_22 (2.445 : ℝ) := by
  simp only [Close2624, s241_22, max_def]
  norm_num
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

theorem close_s241_23 : Close2624 s241_23 (2.445 : ℝ) := by
  simp only [Close2624, s241_23, max_def]
  norm_num
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

theorem close_s241_24 : Close2624 s241_24 (2.445 : ℝ) := by
  simp only [Close2624, s241_24, max_def]
  norm_num
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

theorem close_sA_1 : Close2624 sA_1 (2.445 : ℝ) := by
  simp only [Close2624, sA_1, max_def]
  norm_num
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

theorem close_sA_2 : Close2624 sA_2 (2.445 : ℝ) := by
  simp only [Close2624, sA_2, max_def]
  norm_num
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

theorem close_sA_3 : Close2624 sA_3 (2.445 : ℝ) := by
  simp only [Close2624, sA_3, max_def]
  norm_num
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

theorem close_sA_4 : Close2624 sA_4 (2.445 : ℝ) := by
  simp only [Close2624, sA_4, max_def]
  norm_num
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

theorem close_sA_5 : Close2624 sA_5 (2.445 : ℝ) := by
  simp only [Close2624, sA_5, max_def]
  norm_num
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

theorem close_sA_6 : Close2624 sA_6 (2.445 : ℝ) := by
  simp only [Close2624, sA_6, max_def]
  norm_num
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

theorem close_sA_7 : Close2624 sA_7 (2.445 : ℝ) := by
  simp only [Close2624, sA_7, max_def]
  norm_num
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

theorem close_sA_8 : Close2624 sA_8 (2.445 : ℝ) := by
  simp only [Close2624, sA_8, max_def]
  norm_num
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

theorem close_sA_9 : Close2624 sA_9 (2.445 : ℝ) := by
  simp only [Close2624, sA_9, max_def]
  norm_num
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

theorem close_sA_10 : Close2624 sA_10 (2.445 : ℝ) := by
  simp only [Close2624, sA_10, max_def]
  norm_num
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

theorem close_sA_11 : Close2624 sA_11 (2.445 : ℝ) := by
  simp only [Close2624, sA_11, max_def]
  norm_num
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

theorem close_sA_12 : Close2624 sA_12 (2.445 : ℝ) := by
  simp only [Close2624, sA_12, max_def]
  norm_num
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

theorem close_sA_13 : Close2624 sA_13 (2.445 : ℝ) := by
  simp only [Close2624, sA_13, max_def]
  norm_num
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

theorem close_sA_14 : Close2624 sA_14 (2.445 : ℝ) := by
  simp only [Close2624, sA_14, max_def]
  norm_num
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

theorem close_sA_15 : Close2624 sA_15 (2.445 : ℝ) := by
  simp only [Close2624, sA_15, max_def]
  norm_num
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

set_option maxHeartbeats 2000000 in
/-- **The cover of `[2.115246, 2.493552]`** by the 39 slices of Table 2 (the first 24 in `tab241`,
the last 15 in `tabA`), with `u` by the range of `R`: `u = 2.420, 2.430, 2.440, 2.445` for
`R ≤ 2.250`, `≤ 2.35194`, `≤ 2.370`, `> 2.370`. -/
theorem cover2624 (p : ℝ) (h1 : 2.115246 ≤ p) (h2 : p ≤ 2.493552) : ∃ e : Slice241, ∃ u : ℝ,
    (e ∈ tab241 ∨ e ∈ tabA) ∧ PoleHyp e ∧ Close2624 e u ∧ e.ℓ ≤ p ∧ p ≤ e.R ∧
    (p < 2.25 → u ≤ 2.42) ∧ (p < 2.35 → u ≤ 2.43) ∧ (p < 2.37 → u ≤ 2.44) ∧ u ≤ 2.445 := by
  rcases le_or_gt p (2.135 : ℝ) with h0 | h0
  · exact ⟨s241_1, (2.42 : ℝ), Or.inl (List.Mem.head _), (good241_all s241_1 (List.Mem.head _)), close_s241_1, by simp only [s241_1]; linarith, by simp only [s241_1]; linarith, fun _ => by norm_num, fun _ => by norm_num, fun _ => by norm_num, by norm_num⟩
  rcases le_or_gt p (2.15 : ℝ) with h1 | h1
  · exact ⟨s241_2, (2.42 : ℝ), Or.inl (List.Mem.tail _ (List.Mem.head _)), (good241_all s241_2 (List.Mem.tail _ (List.Mem.head _))), close_s241_2, by simp only [s241_2]; linarith, by simp only [s241_2]; linarith, fun _ => by norm_num, fun _ => by norm_num, fun _ => by norm_num, by norm_num⟩
  rcases le_or_gt p (2.17 : ℝ) with h2 | h2
  · exact ⟨s241_3, (2.42 : ℝ), Or.inl (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), (good241_all s241_3 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), close_s241_3, by simp only [s241_3]; linarith, by simp only [s241_3]; linarith, fun _ => by norm_num, fun _ => by norm_num, fun _ => by norm_num, by norm_num⟩
  rcases le_or_gt p (2.185 : ℝ) with h3 | h3
  · exact ⟨s241_4, (2.42 : ℝ), Or.inl (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), (good241_all s241_4 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), close_s241_4, by simp only [s241_4]; linarith, by simp only [s241_4]; linarith, fun _ => by norm_num, fun _ => by norm_num, fun _ => by norm_num, by norm_num⟩
  rcases le_or_gt p (2.2 : ℝ) with h4 | h4
  · exact ⟨s241_5, (2.42 : ℝ), Or.inl (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), (good241_all s241_5 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))), close_s241_5, by simp only [s241_5]; linarith, by simp only [s241_5]; linarith, fun _ => by norm_num, fun _ => by norm_num, fun _ => by norm_num, by norm_num⟩
  rcases le_or_gt p (2.215 : ℝ) with h5 | h5
  · exact ⟨s241_6, (2.42 : ℝ), Or.inl (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))), (good241_all s241_6 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), close_s241_6, by simp only [s241_6]; linarith, by simp only [s241_6]; linarith, fun _ => by norm_num, fun _ => by norm_num, fun _ => by norm_num, by norm_num⟩
  rcases le_or_gt p (2.23 : ℝ) with h6 | h6
  · exact ⟨s241_7, (2.42 : ℝ), Or.inl (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), (good241_all s241_7 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))), close_s241_7, by simp only [s241_7]; linarith, by simp only [s241_7]; linarith, fun _ => by norm_num, fun _ => by norm_num, fun _ => by norm_num, by norm_num⟩
  rcases le_or_gt p (2.24 : ℝ) with h7 | h7
  · exact ⟨s241_8, (2.42 : ℝ), Or.inl (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))), (good241_all s241_8 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))), close_s241_8, by simp only [s241_8]; linarith, by simp only [s241_8]; linarith, fun _ => by norm_num, fun _ => by norm_num, fun _ => by norm_num, by norm_num⟩
  rcases le_or_gt p (2.25 : ℝ) with h8 | h8
  · exact ⟨s241_9, (2.42 : ℝ), Or.inl (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))), (good241_all s241_9 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))), close_s241_9, by simp only [s241_9]; linarith, by simp only [s241_9]; linarith, fun _ => by norm_num, fun _ => by norm_num, fun _ => by norm_num, by norm_num⟩
  rcases le_or_gt p (2.26 : ℝ) with h9 | h9
  · exact ⟨s241_10, (2.43 : ℝ), Or.inl (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))), (good241_all s241_10 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))), close_s241_10, by simp only [s241_10]; linarith, by simp only [s241_10]; linarith, fun h => by linarith, fun _ => by norm_num, fun _ => by norm_num, by norm_num⟩
  rcases le_or_gt p (2.27 : ℝ) with h10 | h10
  · exact ⟨s241_11, (2.43 : ℝ), Or.inl (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))), (good241_all s241_11 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))), close_s241_11, by simp only [s241_11]; linarith, by simp only [s241_11]; linarith, fun h => by linarith, fun _ => by norm_num, fun _ => by norm_num, by norm_num⟩
  rcases le_or_gt p (2.28 : ℝ) with h11 | h11
  · exact ⟨s241_12, (2.43 : ℝ), Or.inl (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))), (good241_all s241_12 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))), close_s241_12, by simp only [s241_12]; linarith, by simp only [s241_12]; linarith, fun h => by linarith, fun _ => by norm_num, fun _ => by norm_num, by norm_num⟩
  rcases le_or_gt p (2.292 : ℝ) with h12 | h12
  · exact ⟨s241_13, (2.43 : ℝ), Or.inl (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))), (good241_all s241_13 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))), close_s241_13, by simp only [s241_13]; linarith, by simp only [s241_13]; linarith, fun h => by linarith, fun _ => by norm_num, fun _ => by norm_num, by norm_num⟩
  rcases le_or_gt p (2.303 : ℝ) with h13 | h13
  · exact ⟨s241_14, (2.43 : ℝ), Or.inl (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))), (good241_all s241_14 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))), close_s241_14, by simp only [s241_14]; linarith, by simp only [s241_14]; linarith, fun h => by linarith, fun _ => by norm_num, fun _ => by norm_num, by norm_num⟩
  rcases le_or_gt p (2.313 : ℝ) with h14 | h14
  · exact ⟨s241_15, (2.43 : ℝ), Or.inl (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))), (good241_all s241_15 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))), close_s241_15, by simp only [s241_15]; linarith, by simp only [s241_15]; linarith, fun h => by linarith, fun _ => by norm_num, fun _ => by norm_num, by norm_num⟩
  rcases le_or_gt p (2.322 : ℝ) with h15 | h15
  · exact ⟨s241_16, (2.43 : ℝ), Or.inl (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))), (good241_all s241_16 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))), close_s241_16, by simp only [s241_16]; linarith, by simp only [s241_16]; linarith, fun h => by linarith, fun _ => by norm_num, fun _ => by norm_num, by norm_num⟩
  rcases le_or_gt p (2.332 : ℝ) with h16 | h16
  · exact ⟨s241_17, (2.43 : ℝ), Or.inl (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))), (good241_all s241_17 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))), close_s241_17, by simp only [s241_17]; linarith, by simp only [s241_17]; linarith, fun h => by linarith, fun _ => by norm_num, fun _ => by norm_num, by norm_num⟩
  rcases le_or_gt p (2.342 : ℝ) with h17 | h17
  · exact ⟨s241_18, (2.43 : ℝ), Or.inl (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))), (good241_all s241_18 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))), close_s241_18, by simp only [s241_18]; linarith, by simp only [s241_18]; linarith, fun h => by linarith, fun _ => by norm_num, fun _ => by norm_num, by norm_num⟩
  rcases le_or_gt p (2.35194 : ℝ) with h18 | h18
  · exact ⟨s241_19, (2.43 : ℝ), Or.inl (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))), (good241_all s241_19 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))), close_s241_19, by simp only [s241_19]; linarith, by simp only [s241_19]; linarith, fun h => by linarith, fun _ => by norm_num, fun _ => by norm_num, by norm_num⟩
  rcases le_or_gt p (2.361 : ℝ) with h19 | h19
  · exact ⟨s241_20, (2.44 : ℝ), Or.inl (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))), (good241_all s241_20 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))), close_s241_20, by simp only [s241_20]; linarith, by simp only [s241_20]; linarith, fun h => by linarith, fun h => by linarith, fun _ => by norm_num, by norm_num⟩
  rcases le_or_gt p (2.37 : ℝ) with h20 | h20
  · exact ⟨s241_21, (2.44 : ℝ), Or.inl (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))), (good241_all s241_21 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))), close_s241_21, by simp only [s241_21]; linarith, by simp only [s241_21]; linarith, fun h => by linarith, fun h => by linarith, fun _ => by norm_num, by norm_num⟩
  rcases le_or_gt p (2.374 : ℝ) with h21 | h21
  · exact ⟨s241_22, (2.445 : ℝ), Or.inl (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))), (good241_all s241_22 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))), close_s241_22, by simp only [s241_22]; linarith, by simp only [s241_22]; linarith, fun h => by linarith, fun h => by linarith, fun h => by linarith, by norm_num⟩
  rcases le_or_gt p (2.379 : ℝ) with h22 | h22
  · exact ⟨s241_23, (2.445 : ℝ), Or.inl (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))), (good241_all s241_23 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))), close_s241_23, by simp only [s241_23]; linarith, by simp only [s241_23]; linarith, fun h => by linarith, fun h => by linarith, fun h => by linarith, by norm_num⟩
  rcases le_or_gt p (2.385 : ℝ) with h23 | h23
  · exact ⟨s241_24, (2.445 : ℝ), Or.inl (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))), (good241_all s241_24 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))), close_s241_24, by simp only [s241_24]; linarith, by simp only [s241_24]; linarith, fun h => by linarith, fun h => by linarith, fun h => by linarith, by norm_num⟩
  rcases le_or_gt p (2.398 : ℝ) with h24 | h24
  · exact ⟨sA_1, (2.445 : ℝ), Or.inr (List.Mem.head _), poleA_1, close_sA_1, by simp only [sA_1]; linarith, by simp only [sA_1]; linarith, fun h => by linarith, fun h => by linarith, fun h => by linarith, by norm_num⟩
  rcases le_or_gt p (2.41 : ℝ) with h25 | h25
  · exact ⟨sA_2, (2.445 : ℝ), Or.inr (List.Mem.tail _ (List.Mem.head _)), poleA_2, close_sA_2, by simp only [sA_2]; linarith, by simp only [sA_2]; linarith, fun h => by linarith, fun h => by linarith, fun h => by linarith, by norm_num⟩
  rcases le_or_gt p (2.42 : ℝ) with h26 | h26
  · exact ⟨sA_3, (2.445 : ℝ), Or.inr (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), poleA_3, close_sA_3, by simp only [sA_3]; linarith, by simp only [sA_3]; linarith, fun h => by linarith, fun h => by linarith, fun h => by linarith, by norm_num⟩
  rcases le_or_gt p (2.43 : ℝ) with h27 | h27
  · exact ⟨sA_4, (2.445 : ℝ), Or.inr (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), poleA_4, close_sA_4, by simp only [sA_4]; linarith, by simp only [sA_4]; linarith, fun h => by linarith, fun h => by linarith, fun h => by linarith, by norm_num⟩
  rcases le_or_gt p (2.44 : ℝ) with h28 | h28
  · exact ⟨sA_5, (2.445 : ℝ), Or.inr (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), poleA_5, close_sA_5, by simp only [sA_5]; linarith, by simp only [sA_5]; linarith, fun h => by linarith, fun h => by linarith, fun h => by linarith, by norm_num⟩
  rcases le_or_gt p (2.445 : ℝ) with h29 | h29
  · exact ⟨sA_6, (2.445 : ℝ), Or.inr (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))), poleA_6, close_sA_6, by simp only [sA_6]; linarith, by simp only [sA_6]; linarith, fun h => by linarith, fun h => by linarith, fun h => by linarith, by norm_num⟩
  rcases le_or_gt p (2.45 : ℝ) with h30 | h30
  · exact ⟨sA_7, (2.445 : ℝ), Or.inr (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), poleA_7, close_sA_7, by simp only [sA_7]; linarith, by simp only [sA_7]; linarith, fun h => by linarith, fun h => by linarith, fun h => by linarith, by norm_num⟩
  rcases le_or_gt p (2.455 : ℝ) with h31 | h31
  · exact ⟨sA_8, (2.445 : ℝ), Or.inr (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))), poleA_8, close_sA_8, by simp only [sA_8]; linarith, by simp only [sA_8]; linarith, fun h => by linarith, fun h => by linarith, fun h => by linarith, by norm_num⟩
  rcases le_or_gt p (2.46 : ℝ) with h32 | h32
  · exact ⟨sA_9, (2.445 : ℝ), Or.inr (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))), poleA_9, close_sA_9, by simp only [sA_9]; linarith, by simp only [sA_9]; linarith, fun h => by linarith, fun h => by linarith, fun h => by linarith, by norm_num⟩
  rcases le_or_gt p (2.466 : ℝ) with h33 | h33
  · exact ⟨sA_10, (2.445 : ℝ), Or.inr (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))), poleA_10, close_sA_10, by simp only [sA_10]; linarith, by simp only [sA_10]; linarith, fun h => by linarith, fun h => by linarith, fun h => by linarith, by norm_num⟩
  rcases le_or_gt p (2.47 : ℝ) with h34 | h34
  · exact ⟨sA_11, (2.445 : ℝ), Or.inr (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))), poleA_11, close_sA_11, by simp only [sA_11]; linarith, by simp only [sA_11]; linarith, fun h => by linarith, fun h => by linarith, fun h => by linarith, by norm_num⟩
  rcases le_or_gt p (2.474 : ℝ) with h35 | h35
  · exact ⟨sA_12, (2.445 : ℝ), Or.inr (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))), poleA_12, close_sA_12, by simp only [sA_12]; linarith, by simp only [sA_12]; linarith, fun h => by linarith, fun h => by linarith, fun h => by linarith, by norm_num⟩
  rcases le_or_gt p (2.48 : ℝ) with h36 | h36
  · exact ⟨sA_13, (2.445 : ℝ), Or.inr (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))), poleA_13, close_sA_13, by simp only [sA_13]; linarith, by simp only [sA_13]; linarith, fun h => by linarith, fun h => by linarith, fun h => by linarith, by norm_num⟩
  rcases le_or_gt p (2.484 : ℝ) with h37 | h37
  · exact ⟨sA_14, (2.445 : ℝ), Or.inr (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))), poleA_14, close_sA_14, by simp only [sA_14]; linarith, by simp only [sA_14]; linarith, fun h => by linarith, fun h => by linarith, fun h => by linarith, by norm_num⟩
  exact ⟨sA_15, (2.445 : ℝ), Or.inr (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))), poleA_15, close_sA_15, by simp only [sA_15]; linarith, by simp only [sA_15]; linarith, fun h => by linarith, fun h => by linarith, fun h => by linarith, by norm_num⟩

end D4Packing.CasePairs
