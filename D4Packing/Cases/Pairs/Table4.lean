/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.Table4Steps

/-!
# Rows 1–10 of Table 4

The steps of rows 1–10 of Table 4 and the vertex checks `VB` of Lemma 6.4 for them, used for the
pair (26,24) in Section E.2; the file is written by a program.
-/

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

theorem dSl_row1_0 : dSl G 0 (9/4 : ℝ) 0 = (735/1553 : ℝ) := by
  simp only [dSl, aSl, vSl, f2, ↓reduceIte]; norm_num [G, max_def]
theorem dSl_row1_1 : dSl G 0 (9/4 : ℝ) 1 = (147/244 : ℝ) := by
  simp only [dSl, aSl, vSl, f2, Fin.isValue, one_ne_zero, ↓reduceIte]; norm_num [G, max_def]
theorem vb_row1 : VB G (735/1553 : ℝ) (147/244 : ℝ) (0.11525 / (735/1553 : ℝ)) (((9/4 : ℝ) - 2.115) / (147/244 : ℝ)) (0.000246 / (147/244 : ℝ)) (0.000246 / (147/244 : ℝ)) (G (2.115 + (147/244 : ℝ) * (0.000246 / (147/244 : ℝ)))) (3953/1250000 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ e e' tf he he' h0 h1 hs
    obtain rfl : tf = 1 - K * (0.11525 / (735/1553 : ℝ)) - e - e' := by linarith
    have hK : K ≤ 4 := by
      by_contra h; push Not at h
      have h5 : (5 : ℝ) ≤ K := by exact_mod_cast h
      rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> norm_num at h0 <;> linarith
    interval_cases K <;> rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;>
      (revert h0 h1; norm_num [G, max_def, omk])
  · intro K _ e' tf he' h0 h1 hs
    obtain rfl : tf = 1 - K * (0.11525 / (735/1553 : ℝ)) - e' := by linarith
    have hK : K ≤ 4 := by
      by_contra h; push Not at h
      have h5 : (5 : ℝ) ≤ K := by exact_mod_cast h
      rcases he' with rfl | rfl <;> norm_num at h0 <;> linarith
    interval_cases K <;> rcases he' with rfl | rfl <;> (revert h0 h1; norm_num [G, max_def, omk])
  · intro K _ e tf he h0 h1 hs
    obtain rfl : tf = 1 - K * (0.11525 / (735/1553 : ℝ)) - e := by linarith
    have hK : K ≤ 4 := by
      by_contra h; push Not at h
      have h5 : (5 : ℝ) ≤ K := by exact_mod_cast h
      rcases he with rfl | rfl <;> norm_num at h0 <;> linarith
    interval_cases K <;> rcases he with rfl | rfl <;> (revert h0 h1; norm_num [G, max_def, omk])

theorem dSl_row2_0 : dSl G 0 (91/40 : ℝ) 0 = (735/1553 : ℝ) := by
  simp only [dSl, aSl, vSl, f2, ↓reduceIte]; norm_num [G, max_def]
theorem dSl_row2_1 : dSl G 0 (91/40 : ℝ) 1 = (441/712 : ℝ) := by
  simp only [dSl, aSl, vSl, f2, Fin.isValue, one_ne_zero, ↓reduceIte]; norm_num [G, max_def]
theorem vb_row2 : VB G (735/1553 : ℝ) (441/712 : ℝ) (0.11525 / (735/1553 : ℝ)) (((91/40 : ℝ) - 2.115) / (441/712 : ℝ)) (0.000246 / (441/712 : ℝ)) (224081/1000000 : ℝ) (G (9/4 : ℝ)) (4817/10000000 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ e e' tf he he' h0 h1 hs
    obtain rfl : tf = 1 - K * (0.11525 / (735/1553 : ℝ)) - e - e' := by linarith
    have hK : K ≤ 4 := by
      by_contra h; push Not at h
      have h5 : (5 : ℝ) ≤ K := by exact_mod_cast h
      rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> norm_num at h0 <;> linarith
    interval_cases K <;> rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;>
      (revert h0 h1; norm_num [G, max_def, omk])
  · intro K _ e' tf he' h0 h1 hs
    obtain rfl : tf = 1 - K * (0.11525 / (735/1553 : ℝ)) - e' := by linarith
    have hK : K ≤ 4 := by
      by_contra h; push Not at h
      have h5 : (5 : ℝ) ≤ K := by exact_mod_cast h
      rcases he' with rfl | rfl <;> norm_num at h0 <;> linarith
    interval_cases K <;> rcases he' with rfl | rfl <;> (revert h0 h1; norm_num [G, max_def, omk])
  · intro K _ e tf he h0 h1 hs
    obtain rfl : tf = 1 - K * (0.11525 / (735/1553 : ℝ)) - e := by linarith
    have hK : K ≤ 4 := by
      by_contra h; push Not at h
      have h5 : (5 : ℝ) ≤ K := by exact_mod_cast h
      rcases he with rfl | rfl <;> norm_num at h0 <;> linarith
    interval_cases K <;> rcases he with rfl | rfl <;> (revert h0 h1; norm_num [G, max_def, omk])

theorem dSl_row3_0 : dSl G 0 (23/10 : ℝ) 0 = (735/1553 : ℝ) := by
  simp only [dSl, aSl, vSl, f2, ↓reduceIte]; norm_num [G, max_def]
theorem dSl_row3_1 : dSl G 0 (23/10 : ℝ) 1 = (441/692 : ℝ) := by
  simp only [dSl, aSl, vSl, f2, Fin.isValue, one_ne_zero, ↓reduceIte]; norm_num [G, max_def]
theorem vb_row3 : VB G (735/1553 : ℝ) (441/692 : ℝ) (0.11525 / (735/1553 : ℝ)) (((23/10 : ℝ) - 2.115) / (441/692 : ℝ)) (0.000246 / (441/692 : ℝ)) (258321/1000000 : ℝ) (G (91/40 : ℝ)) (2961/2000000 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ e e' tf he he' h0 h1 hs
    obtain rfl : tf = 1 - K * (0.11525 / (735/1553 : ℝ)) - e - e' := by linarith
    have hK : K ≤ 4 := by
      by_contra h; push Not at h
      have h5 : (5 : ℝ) ≤ K := by exact_mod_cast h
      rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> norm_num at h0 <;> linarith
    interval_cases K <;> rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;>
      (revert h0 h1; norm_num [G, max_def, omk])
  · intro K _ e' tf he' h0 h1 hs
    obtain rfl : tf = 1 - K * (0.11525 / (735/1553 : ℝ)) - e' := by linarith
    have hK : K ≤ 4 := by
      by_contra h; push Not at h
      have h5 : (5 : ℝ) ≤ K := by exact_mod_cast h
      rcases he' with rfl | rfl <;> norm_num at h0 <;> linarith
    interval_cases K <;> rcases he' with rfl | rfl <;> (revert h0 h1; norm_num [G, max_def, omk])
  · intro K _ e tf he h0 h1 hs
    obtain rfl : tf = 1 - K * (0.11525 / (735/1553 : ℝ)) - e := by linarith
    have hK : K ≤ 4 := by
      by_contra h; push Not at h
      have h5 : (5 : ℝ) ≤ K := by exact_mod_cast h
      rcases he with rfl | rfl <;> norm_num at h0 <;> linarith
    interval_cases K <;> rcases he with rfl | rfl <;> (revert h0 h1; norm_num [G, max_def, omk])

theorem dSl_row4_0 : dSl G 0 (231/100 : ℝ) 0 = (735/1553 : ℝ) := by
  simp only [dSl, aSl, vSl, f2, ↓reduceIte]; norm_num [G, max_def]
theorem dSl_row4_1 : dSl G 0 (231/100 : ℝ) 1 = (49/76 : ℝ) := by
  simp only [dSl, aSl, vSl, f2, Fin.isValue, one_ne_zero, ↓reduceIte]; norm_num [G, max_def]
theorem vb_row4 : VB G (735/1553 : ℝ) (49/76 : ℝ) (0.11525 / (735/1553 : ℝ)) (((231/100 : ℝ) - 2.115) / (49/76 : ℝ)) (0.000246 / (49/76 : ℝ)) (145147/500000 : ℝ) (G (23/10 : ℝ)) (1079/400000 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ e e' tf he he' h0 h1 hs
    obtain rfl : tf = 1 - K * (0.11525 / (735/1553 : ℝ)) - e - e' := by linarith
    have hK : K ≤ 4 := by
      by_contra h; push Not at h
      have h5 : (5 : ℝ) ≤ K := by exact_mod_cast h
      rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> norm_num at h0 <;> linarith
    interval_cases K <;> rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;>
      (revert h0 h1; norm_num [G, max_def, omk])
  · intro K _ e' tf he' h0 h1 hs
    obtain rfl : tf = 1 - K * (0.11525 / (735/1553 : ℝ)) - e' := by linarith
    have hK : K ≤ 4 := by
      by_contra h; push Not at h
      have h5 : (5 : ℝ) ≤ K := by exact_mod_cast h
      rcases he' with rfl | rfl <;> norm_num at h0 <;> linarith
    interval_cases K <;> rcases he' with rfl | rfl <;> (revert h0 h1; norm_num [G, max_def, omk])
  · intro K _ e tf he h0 h1 hs
    obtain rfl : tf = 1 - K * (0.11525 / (735/1553 : ℝ)) - e := by linarith
    have hK : K ≤ 4 := by
      by_contra h; push Not at h
      have h5 : (5 : ℝ) ≤ K := by exact_mod_cast h
      rcases he with rfl | rfl <;> norm_num at h0 <;> linarith
    interval_cases K <;> rcases he with rfl | rfl <;> (revert h0 h1; norm_num [G, max_def, omk])

theorem dSl_row5_0 : dSl G 0 (1159/500 : ℝ) 0 = (735/1553 : ℝ) := by
  simp only [dSl, aSl, vSl, f2, ↓reduceIte]; norm_num [G, max_def]
theorem dSl_row5_1 : dSl G 0 (1159/500 : ℝ) 1 = (315/484 : ℝ) := by
  simp only [dSl, aSl, vSl, f2, Fin.isValue, one_ne_zero, ↓reduceIte]; norm_num [G, max_def]
theorem vb_row5 : VB G (735/1553 : ℝ) (315/484 : ℝ) (0.11525 / (735/1553 : ℝ)) (((1159/500 : ℝ) - 2.115) / (315/484 : ℝ)) (0.000246 / (315/484 : ℝ)) (18903/62500 : ℝ) (G (231/100 : ℝ)) (39579/10000000 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ e e' tf he he' h0 h1 hs
    obtain rfl : tf = 1 - K * (0.11525 / (735/1553 : ℝ)) - e - e' := by linarith
    have hK : K ≤ 4 := by
      by_contra h; push Not at h
      have h5 : (5 : ℝ) ≤ K := by exact_mod_cast h
      rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> norm_num at h0 <;> linarith
    interval_cases K <;> rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;>
      (revert h0 h1; norm_num [G, max_def, omk])
  · intro K _ e' tf he' h0 h1 hs
    obtain rfl : tf = 1 - K * (0.11525 / (735/1553 : ℝ)) - e' := by linarith
    have hK : K ≤ 4 := by
      by_contra h; push Not at h
      have h5 : (5 : ℝ) ≤ K := by exact_mod_cast h
      rcases he' with rfl | rfl <;> norm_num at h0 <;> linarith
    interval_cases K <;> rcases he' with rfl | rfl <;> (revert h0 h1; norm_num [G, max_def, omk])
  · intro K _ e tf he h0 h1 hs
    obtain rfl : tf = 1 - K * (0.11525 / (735/1553 : ℝ)) - e := by linarith
    have hK : K ≤ 4 := by
      by_contra h; push Not at h
      have h5 : (5 : ℝ) ≤ K := by exact_mod_cast h
      rcases he with rfl | rfl <;> norm_num at h0 <;> linarith
    interval_cases K <;> rcases he with rfl | rfl <;> (revert h0 h1; norm_num [G, max_def, omk])

theorem dSl_row6_0 : dSl G 0 (233/100 : ℝ) 0 = (735/1553 : ℝ) := by
  simp only [dSl, aSl, vSl, f2, ↓reduceIte]; norm_num [G, max_def]
theorem dSl_row6_1 : dSl G 0 (233/100 : ℝ) 1 = (441/668 : ℝ) := by
  simp only [dSl, aSl, vSl, f2, Fin.isValue, one_ne_zero, ↓reduceIte]; norm_num [G, max_def]
theorem vb_row6 : VB G (735/1553 : ℝ) (441/668 : ℝ) (0.11525 / (735/1553 : ℝ)) (((233/100 : ℝ) - 2.115) / (441/668 : ℝ)) (0.000246 / (441/668 : ℝ)) (311911/1000000 : ℝ) (G (1159/500 : ℝ)) (48293/10000000 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ e e' tf he he' h0 h1 hs
    obtain rfl : tf = 1 - K * (0.11525 / (735/1553 : ℝ)) - e - e' := by linarith
    have hK : K ≤ 4 := by
      by_contra h; push Not at h
      have h5 : (5 : ℝ) ≤ K := by exact_mod_cast h
      rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> norm_num at h0 <;> linarith
    interval_cases K <;> rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;>
      (revert h0 h1; norm_num [G, max_def, omk])
  · intro K _ e' tf he' h0 h1 hs
    obtain rfl : tf = 1 - K * (0.11525 / (735/1553 : ℝ)) - e' := by linarith
    have hK : K ≤ 4 := by
      by_contra h; push Not at h
      have h5 : (5 : ℝ) ≤ K := by exact_mod_cast h
      rcases he' with rfl | rfl <;> norm_num at h0 <;> linarith
    interval_cases K <;> rcases he' with rfl | rfl <;> (revert h0 h1; norm_num [G, max_def, omk])
  · intro K _ e tf he h0 h1 hs
    obtain rfl : tf = 1 - K * (0.11525 / (735/1553 : ℝ)) - e := by linarith
    have hK : K ≤ 4 := by
      by_contra h; push Not at h
      have h5 : (5 : ℝ) ≤ K := by exact_mod_cast h
      rcases he with rfl | rfl <;> norm_num at h0 <;> linarith
    interval_cases K <;> rcases he with rfl | rfl <;> (revert h0 h1; norm_num [G, max_def, omk])

theorem dSl_row7_0 : dSl G 0 (471/200 : ℝ) 0 = (735/1553 : ℝ) := by
  simp only [dSl, aSl, vSl, f2, ↓reduceIte]; norm_num [G, max_def]
theorem dSl_row7_1 : dSl G 0 (471/200 : ℝ) 1 = (49/72 : ℝ) := by
  simp only [dSl, aSl, vSl, f2, Fin.isValue, one_ne_zero, ↓reduceIte]; norm_num [G, max_def]
theorem vb_row7 : VB G (735/1553 : ℝ) (49/72 : ℝ) (0.11525 / (735/1553 : ℝ)) (((471/200 : ℝ) - 2.115) / (49/72 : ℝ)) (0.000246 / (49/72 : ℝ)) (81417/250000 : ℝ) (G (233/100 : ℝ)) (5383/1000000 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ e e' tf he he' h0 h1 hs
    obtain rfl : tf = 1 - K * (0.11525 / (735/1553 : ℝ)) - e - e' := by linarith
    have hK : K ≤ 4 := by
      by_contra h; push Not at h
      have h5 : (5 : ℝ) ≤ K := by exact_mod_cast h
      rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> norm_num at h0 <;> linarith
    interval_cases K <;> rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;>
      (revert h0 h1; norm_num [G, max_def, omk])
  · intro K _ e' tf he' h0 h1 hs
    obtain rfl : tf = 1 - K * (0.11525 / (735/1553 : ℝ)) - e' := by linarith
    have hK : K ≤ 4 := by
      by_contra h; push Not at h
      have h5 : (5 : ℝ) ≤ K := by exact_mod_cast h
      rcases he' with rfl | rfl <;> norm_num at h0 <;> linarith
    interval_cases K <;> rcases he' with rfl | rfl <;> (revert h0 h1; norm_num [G, max_def, omk])
  · intro K _ e tf he h0 h1 hs
    obtain rfl : tf = 1 - K * (0.11525 / (735/1553 : ℝ)) - e := by linarith
    have hK : K ≤ 4 := by
      by_contra h; push Not at h
      have h5 : (5 : ℝ) ≤ K := by exact_mod_cast h
      rcases he with rfl | rfl <;> norm_num at h0 <;> linarith
    interval_cases K <;> rcases he with rfl | rfl <;> (revert h0 h1; norm_num [G, max_def, omk])

theorem dSl_row8_0 : dSl G 0 (477/200 : ℝ) 0 = (735/1553 : ℝ) := by
  simp only [dSl, aSl, vSl, f2, ↓reduceIte]; norm_num [G, max_def]
theorem dSl_row8_1 : dSl G 0 (477/200 : ℝ) 1 = (147/208 : ℝ) := by
  simp only [dSl, aSl, vSl, f2, Fin.isValue, one_ne_zero, ↓reduceIte]; norm_num [G, max_def]
theorem vb_row8 : VB G (735/1553 : ℝ) (147/208 : ℝ) (0.11525 / (735/1553 : ℝ)) (((477/200 : ℝ) - 2.115) / (147/208 : ℝ)) (0.000246 / (147/208 : ℝ)) (352653/1000000 : ℝ) (G (471/200 : ℝ)) (49/50000 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ e e' tf he he' h0 h1 hs
    obtain rfl : tf = 1 - K * (0.11525 / (735/1553 : ℝ)) - e - e' := by linarith
    have hK : K ≤ 4 := by
      by_contra h; push Not at h
      have h5 : (5 : ℝ) ≤ K := by exact_mod_cast h
      rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> norm_num at h0 <;> linarith
    interval_cases K <;> rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;>
      (revert h0 h1; norm_num [G, max_def, omk])
  · intro K _ e' tf he' h0 h1 hs
    obtain rfl : tf = 1 - K * (0.11525 / (735/1553 : ℝ)) - e' := by linarith
    have hK : K ≤ 4 := by
      by_contra h; push Not at h
      have h5 : (5 : ℝ) ≤ K := by exact_mod_cast h
      rcases he' with rfl | rfl <;> norm_num at h0 <;> linarith
    interval_cases K <;> rcases he' with rfl | rfl <;> (revert h0 h1; norm_num [G, max_def, omk])
  · intro K _ e tf he h0 h1 hs
    obtain rfl : tf = 1 - K * (0.11525 / (735/1553 : ℝ)) - e := by linarith
    have hK : K ≤ 4 := by
      by_contra h; push Not at h
      have h5 : (5 : ℝ) ≤ K := by exact_mod_cast h
      rcases he with rfl | rfl <;> norm_num at h0 <;> linarith
    interval_cases K <;> rcases he with rfl | rfl <;> (revert h0 h1; norm_num [G, max_def, omk])

theorem dSl_row9_0 : dSl G 0 (12/5 : ℝ) 0 = (735/1553 : ℝ) := by
  simp only [dSl, aSl, vSl, f2, ↓reduceIte]; norm_num [G, max_def]
theorem dSl_row9_1 : dSl G 0 (12/5 : ℝ) 1 = (49/68 : ℝ) := by
  simp only [dSl, aSl, vSl, f2, Fin.isValue, one_ne_zero, ↓reduceIte]; norm_num [G, max_def]
theorem vb_row9 : VB G (735/1553 : ℝ) (49/68 : ℝ) (0.11525 / (735/1553 : ℝ)) (((12/5 : ℝ) - 2.115) / (49/68 : ℝ)) (0.000246 / (49/68 : ℝ)) (9551/25000 : ℝ) (G (477/200 : ℝ)) (5127/2000000 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ e e' tf he he' h0 h1 hs
    obtain rfl : tf = 1 - K * (0.11525 / (735/1553 : ℝ)) - e - e' := by linarith
    have hK : K ≤ 4 := by
      by_contra h; push Not at h
      have h5 : (5 : ℝ) ≤ K := by exact_mod_cast h
      rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> norm_num at h0 <;> linarith
    interval_cases K <;> rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;>
      (revert h0 h1; norm_num [G, max_def, omk])
  · intro K _ e' tf he' h0 h1 hs
    obtain rfl : tf = 1 - K * (0.11525 / (735/1553 : ℝ)) - e' := by linarith
    have hK : K ≤ 4 := by
      by_contra h; push Not at h
      have h5 : (5 : ℝ) ≤ K := by exact_mod_cast h
      rcases he' with rfl | rfl <;> norm_num at h0 <;> linarith
    interval_cases K <;> rcases he' with rfl | rfl <;> (revert h0 h1; norm_num [G, max_def, omk])
  · intro K _ e tf he h0 h1 hs
    obtain rfl : tf = 1 - K * (0.11525 / (735/1553 : ℝ)) - e := by linarith
    have hK : K ≤ 4 := by
      by_contra h; push Not at h
      have h5 : (5 : ℝ) ≤ K := by exact_mod_cast h
      rcases he with rfl | rfl <;> norm_num at h0 <;> linarith
    interval_cases K <;> rcases he with rfl | rfl <;> (revert h0 h1; norm_num [G, max_def, omk])

theorem dSl_row10_0 : dSl Jw 0 (121/50 : ℝ) 0 = (55757100/137457403 : ℝ) := by
  simp only [dSl, aSl, vSl, f2, ↓reduceIte]; norm_num [Jw, G, max_def]
theorem dSl_row10_1 : dSl Jw 0 (121/50 : ℝ) 1 = (1672713/2330324 : ℝ) := by
  simp only [dSl, aSl, vSl, f2, Fin.isValue, one_ne_zero, ↓reduceIte]; norm_num [Jw, G, max_def]
theorem vb_row10 : VB Jw (55757100/137457403 : ℝ) (1672713/2330324 : ℝ) (0.11525 / (55757100/137457403 : ℝ)) (((121/50 : ℝ) - 2.115) / (1672713/2330324 : ℝ)) (0.000246 / (1672713/2330324 : ℝ)) (204821/500000 : ℝ) (Jw (12/5 : ℝ)) (13389/10000000 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ e e' tf he he' h0 h1 hs
    obtain rfl : tf = 1 - K * (0.11525 / (55757100/137457403 : ℝ)) - e - e' := by linarith
    have hK : K ≤ 3 := by
      by_contra h; push Not at h
      have h5 : (4 : ℝ) ≤ K := by exact_mod_cast h
      rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> norm_num at h0 <;> linarith
    interval_cases K <;> rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;>
      (revert h0 h1; norm_num [Jw, G, max_def, omk])
  · intro K _ e' tf he' h0 h1 hs
    obtain rfl : tf = 1 - K * (0.11525 / (55757100/137457403 : ℝ)) - e' := by linarith
    have hK : K ≤ 3 := by
      by_contra h; push Not at h
      have h5 : (4 : ℝ) ≤ K := by exact_mod_cast h
      rcases he' with rfl | rfl <;> norm_num at h0 <;> linarith
    interval_cases K <;> rcases he' with rfl | rfl <;> (revert h0 h1; norm_num [Jw, G, max_def, omk])
  · intro K _ e tf he h0 h1 hs
    obtain rfl : tf = 1 - K * (0.11525 / (55757100/137457403 : ℝ)) - e := by linarith
    have hK : K ≤ 3 := by
      by_contra h; push Not at h
      have h5 : (4 : ℝ) ≤ K := by exact_mod_cast h
      rcases he with rfl | rfl <;> norm_num at h0 <;> linarith
    interval_cases K <;> rcases he with rfl | rfl <;> (revert h0 h1; norm_num [Jw, G, max_def, omk])

/-- **Row 1 of Table 4**: `Σ K₁ < 24 - 0.0031624` for `q ∈ [2.115246, 2.25]`, `p ≥ 2.115246`. -/
theorem rowbound1 (C : StepCert cls26 aSl (vSl (9/4 : ℝ)) (dSl G 0 (9/4 : ℝ))) (y : Fin 26 → E4) (hsep : Sep 2 y)
    (hin : ∀ i : Fin 26, i.val < 24 → 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.11525)
    (hout : ∀ i : Fin 26, 24 ≤ i.val → 2.115246 ≤ ‖y i‖ ∧ ‖y i‖ ≤ (9/4 : ℝ)) :
    ∑ i, K1 ‖y i‖ < 24 - (3953/1250000 : ℝ) := by
  have key := slice_first G G_convexOn (G_antitone.antitoneOn _) G_continuous (9/4 : ℝ) (3953/1250000 : ℝ) (735/1553 : ℝ) (147/244 : ℝ) (by norm_num) (by norm_num) dSl_row1_0 dSl_row1_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_def]) C vb_row1 y hsep hin hout
  have hnorm : ∀ i : Fin 26, 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.64 := fun i => by
    by_cases h : i.val < 24
    · exact ⟨(hin i h).1, by linarith [(hin i h).2]⟩
    · have := hout i (by omega); exact ⟨by linarith, by linarith⟩
  have hK : ∑ i, K1 ‖y i‖ ≤ ∑ i, G ‖y i‖ := sum_le_sum fun i _ => K1_le_G (hnorm i).1
  linarith

/-- **Row 2 of Table 4**: `Σ K₁ < 24 - 0.0004817` for `q ∈ [2.25, 2.275]`, `p ≥ 2.115246`. -/
theorem rowbound2 (C : BentCert aSl (vSl (91/40 : ℝ)) (dSl G 0 (91/40 : ℝ)) 0 (224081/1000000 : ℝ)) (y : Fin 26 → E4) (hsep : Sep 2 y)
    (hin : ∀ i : Fin 26, i.val < 24 → 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.11525)
    (hout : ∀ i : Fin 26, 24 ≤ i.val → 2.115246 ≤ ‖y i‖ ∧ ‖y i‖ ≤ (91/40 : ℝ)) (hq : (9/4 : ℝ) ≤ ‖y i25‖) :
    ∑ i, K1 ‖y i‖ < 24 - (4817/10000000 : ℝ) := by
  have key := slice_floor2624 G G_convexOn (G_antitone.antitoneOn _) G_continuous (9/4 : ℝ) (91/40 : ℝ) (224081/1000000 : ℝ) (4817/10000000 : ℝ) (735/1553 : ℝ) (441/712 : ℝ) (by norm_num) (by norm_num) (by norm_num) dSl_row2_0 dSl_row2_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) C vb_row2 y hsep hin hout hq
  have hnorm : ∀ i : Fin 26, 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.64 := fun i => by
    by_cases h : i.val < 24
    · exact ⟨(hin i h).1, by linarith [(hin i h).2]⟩
    · have := hout i (by omega); exact ⟨by linarith, by linarith⟩
  have hK : ∑ i, K1 ‖y i‖ ≤ ∑ i, G ‖y i‖ := sum_le_sum fun i _ => K1_le_G (hnorm i).1
  linarith

/-- **Row 3 of Table 4**: `Σ K₁ < 24 - 0.0014805` for `q ∈ [2.275, 2.3]`, `p ≥ 2.115246`. -/
theorem rowbound3 (C : BentCert aSl (vSl (23/10 : ℝ)) (dSl G 0 (23/10 : ℝ)) 0 (258321/1000000 : ℝ)) (y : Fin 26 → E4) (hsep : Sep 2 y)
    (hin : ∀ i : Fin 26, i.val < 24 → 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.11525)
    (hout : ∀ i : Fin 26, 24 ≤ i.val → 2.115246 ≤ ‖y i‖ ∧ ‖y i‖ ≤ (23/10 : ℝ)) (hq : (91/40 : ℝ) ≤ ‖y i25‖) :
    ∑ i, K1 ‖y i‖ < 24 - (2961/2000000 : ℝ) := by
  have key := slice_floor2624 G G_convexOn (G_antitone.antitoneOn _) G_continuous (91/40 : ℝ) (23/10 : ℝ) (258321/1000000 : ℝ) (2961/2000000 : ℝ) (735/1553 : ℝ) (441/692 : ℝ) (by norm_num) (by norm_num) (by norm_num) dSl_row3_0 dSl_row3_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) C vb_row3 y hsep hin hout hq
  have hnorm : ∀ i : Fin 26, 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.64 := fun i => by
    by_cases h : i.val < 24
    · exact ⟨(hin i h).1, by linarith [(hin i h).2]⟩
    · have := hout i (by omega); exact ⟨by linarith, by linarith⟩
  have hK : ∑ i, K1 ‖y i‖ ≤ ∑ i, G ‖y i‖ := sum_le_sum fun i _ => K1_le_G (hnorm i).1
  linarith

/-- **Row 4 of Table 4**: `Σ K₁ < 24 - 0.0026975` for `q ∈ [2.3, 2.31]`, `p ≥ 2.115246`. -/
theorem rowbound4 (C : BentCert aSl (vSl (231/100 : ℝ)) (dSl G 0 (231/100 : ℝ)) 0 (145147/500000 : ℝ)) (y : Fin 26 → E4) (hsep : Sep 2 y)
    (hin : ∀ i : Fin 26, i.val < 24 → 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.11525)
    (hout : ∀ i : Fin 26, 24 ≤ i.val → 2.115246 ≤ ‖y i‖ ∧ ‖y i‖ ≤ (231/100 : ℝ)) (hq : (23/10 : ℝ) ≤ ‖y i25‖) :
    ∑ i, K1 ‖y i‖ < 24 - (1079/400000 : ℝ) := by
  have key := slice_floor2624 G G_convexOn (G_antitone.antitoneOn _) G_continuous (23/10 : ℝ) (231/100 : ℝ) (145147/500000 : ℝ) (1079/400000 : ℝ) (735/1553 : ℝ) (49/76 : ℝ) (by norm_num) (by norm_num) (by norm_num) dSl_row4_0 dSl_row4_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) C vb_row4 y hsep hin hout hq
  have hnorm : ∀ i : Fin 26, 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.64 := fun i => by
    by_cases h : i.val < 24
    · exact ⟨(hin i h).1, by linarith [(hin i h).2]⟩
    · have := hout i (by omega); exact ⟨by linarith, by linarith⟩
  have hK : ∑ i, K1 ‖y i‖ ≤ ∑ i, G ‖y i‖ := sum_le_sum fun i _ => K1_le_G (hnorm i).1
  linarith

/-- **Row 5 of Table 4**: `Σ K₁ < 24 - 0.0039579` for `q ∈ [2.31, 2.318]`, `p ≥ 2.115246`. -/
theorem rowbound5 (C : BentCert aSl (vSl (1159/500 : ℝ)) (dSl G 0 (1159/500 : ℝ)) 0 (18903/62500 : ℝ)) (y : Fin 26 → E4) (hsep : Sep 2 y)
    (hin : ∀ i : Fin 26, i.val < 24 → 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.11525)
    (hout : ∀ i : Fin 26, 24 ≤ i.val → 2.115246 ≤ ‖y i‖ ∧ ‖y i‖ ≤ (1159/500 : ℝ)) (hq : (231/100 : ℝ) ≤ ‖y i25‖) :
    ∑ i, K1 ‖y i‖ < 24 - (39579/10000000 : ℝ) := by
  have key := slice_floor2624 G G_convexOn (G_antitone.antitoneOn _) G_continuous (231/100 : ℝ) (1159/500 : ℝ) (18903/62500 : ℝ) (39579/10000000 : ℝ) (735/1553 : ℝ) (315/484 : ℝ) (by norm_num) (by norm_num) (by norm_num) dSl_row5_0 dSl_row5_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) C vb_row5 y hsep hin hout hq
  have hnorm : ∀ i : Fin 26, 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.64 := fun i => by
    by_cases h : i.val < 24
    · exact ⟨(hin i h).1, by linarith [(hin i h).2]⟩
    · have := hout i (by omega); exact ⟨by linarith, by linarith⟩
  have hK : ∑ i, K1 ‖y i‖ ≤ ∑ i, G ‖y i‖ := sum_le_sum fun i _ => K1_le_G (hnorm i).1
  linarith

/-- **Row 6 of Table 4**: `Σ K₁ < 24 - 0.0048293` for `q ∈ [2.318, 2.33]`, `p ≥ 2.115246`. -/
theorem rowbound6 (C : BentCert aSl (vSl (233/100 : ℝ)) (dSl G 0 (233/100 : ℝ)) 0 (311911/1000000 : ℝ)) (y : Fin 26 → E4) (hsep : Sep 2 y)
    (hin : ∀ i : Fin 26, i.val < 24 → 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.11525)
    (hout : ∀ i : Fin 26, 24 ≤ i.val → 2.115246 ≤ ‖y i‖ ∧ ‖y i‖ ≤ (233/100 : ℝ)) (hq : (1159/500 : ℝ) ≤ ‖y i25‖) :
    ∑ i, K1 ‖y i‖ < 24 - (48293/10000000 : ℝ) := by
  have key := slice_floor2624 G G_convexOn (G_antitone.antitoneOn _) G_continuous (1159/500 : ℝ) (233/100 : ℝ) (311911/1000000 : ℝ) (48293/10000000 : ℝ) (735/1553 : ℝ) (441/668 : ℝ) (by norm_num) (by norm_num) (by norm_num) dSl_row6_0 dSl_row6_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) C vb_row6 y hsep hin hout hq
  have hnorm : ∀ i : Fin 26, 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.64 := fun i => by
    by_cases h : i.val < 24
    · exact ⟨(hin i h).1, by linarith [(hin i h).2]⟩
    · have := hout i (by omega); exact ⟨by linarith, by linarith⟩
  have hK : ∑ i, K1 ‖y i‖ ≤ ∑ i, G ‖y i‖ := sum_le_sum fun i _ => K1_le_G (hnorm i).1
  linarith

/-- **Row 7 of Table 4**: `Σ K₁ < 24 - 0.005383` for `q ∈ [2.33, 2.355]`, `p ≥ 2.115246`. -/
theorem rowbound7 (C : BentCert aSl (vSl (471/200 : ℝ)) (dSl G 0 (471/200 : ℝ)) 0 (81417/250000 : ℝ)) (y : Fin 26 → E4) (hsep : Sep 2 y)
    (hin : ∀ i : Fin 26, i.val < 24 → 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.11525)
    (hout : ∀ i : Fin 26, 24 ≤ i.val → 2.115246 ≤ ‖y i‖ ∧ ‖y i‖ ≤ (471/200 : ℝ)) (hq : (233/100 : ℝ) ≤ ‖y i25‖) :
    ∑ i, K1 ‖y i‖ < 24 - (5383/1000000 : ℝ) := by
  have key := slice_floor2624 G G_convexOn (G_antitone.antitoneOn _) G_continuous (233/100 : ℝ) (471/200 : ℝ) (81417/250000 : ℝ) (5383/1000000 : ℝ) (735/1553 : ℝ) (49/72 : ℝ) (by norm_num) (by norm_num) (by norm_num) dSl_row7_0 dSl_row7_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) C vb_row7 y hsep hin hout hq
  have hnorm : ∀ i : Fin 26, 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.64 := fun i => by
    by_cases h : i.val < 24
    · exact ⟨(hin i h).1, by linarith [(hin i h).2]⟩
    · have := hout i (by omega); exact ⟨by linarith, by linarith⟩
  have hK : ∑ i, K1 ‖y i‖ ≤ ∑ i, G ‖y i‖ := sum_le_sum fun i _ => K1_le_G (hnorm i).1
  linarith

/-- **Row 8 of Table 4**: `Σ K₁ < 24 - 0.00098` for `q ∈ [2.355, 2.385]`, `p ≥ 2.115246`. -/
theorem rowbound8 (C : BentCert aSl (vSl (477/200 : ℝ)) (dSl G 0 (477/200 : ℝ)) 0 (352653/1000000 : ℝ)) (y : Fin 26 → E4) (hsep : Sep 2 y)
    (hin : ∀ i : Fin 26, i.val < 24 → 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.11525)
    (hout : ∀ i : Fin 26, 24 ≤ i.val → 2.115246 ≤ ‖y i‖ ∧ ‖y i‖ ≤ (477/200 : ℝ)) (hq : (471/200 : ℝ) ≤ ‖y i25‖) :
    ∑ i, K1 ‖y i‖ < 24 - (49/50000 : ℝ) := by
  have key := slice_floor2624 G G_convexOn (G_antitone.antitoneOn _) G_continuous (471/200 : ℝ) (477/200 : ℝ) (352653/1000000 : ℝ) (49/50000 : ℝ) (735/1553 : ℝ) (147/208 : ℝ) (by norm_num) (by norm_num) (by norm_num) dSl_row8_0 dSl_row8_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) C vb_row8 y hsep hin hout hq
  have hnorm : ∀ i : Fin 26, 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.64 := fun i => by
    by_cases h : i.val < 24
    · exact ⟨(hin i h).1, by linarith [(hin i h).2]⟩
    · have := hout i (by omega); exact ⟨by linarith, by linarith⟩
  have hK : ∑ i, K1 ‖y i‖ ≤ ∑ i, G ‖y i‖ := sum_le_sum fun i _ => K1_le_G (hnorm i).1
  linarith

/-- **Row 9 of Table 4**: `Σ K₁ < 24 - 0.0025635` for `q ∈ [2.385, 2.4]`, `p ≥ 2.115246`. -/
theorem rowbound9 (C : BentCert aSl (vSl (12/5 : ℝ)) (dSl G 0 (12/5 : ℝ)) 0 (9551/25000 : ℝ)) (y : Fin 26 → E4) (hsep : Sep 2 y)
    (hin : ∀ i : Fin 26, i.val < 24 → 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.11525)
    (hout : ∀ i : Fin 26, 24 ≤ i.val → 2.115246 ≤ ‖y i‖ ∧ ‖y i‖ ≤ (12/5 : ℝ)) (hq : (477/200 : ℝ) ≤ ‖y i25‖) :
    ∑ i, K1 ‖y i‖ < 24 - (5127/2000000 : ℝ) := by
  have key := slice_floor2624 G G_convexOn (G_antitone.antitoneOn _) G_continuous (477/200 : ℝ) (12/5 : ℝ) (9551/25000 : ℝ) (5127/2000000 : ℝ) (735/1553 : ℝ) (49/68 : ℝ) (by norm_num) (by norm_num) (by norm_num) dSl_row9_0 dSl_row9_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) C vb_row9 y hsep hin hout hq
  have hnorm : ∀ i : Fin 26, 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.64 := fun i => by
    by_cases h : i.val < 24
    · exact ⟨(hin i h).1, by linarith [(hin i h).2]⟩
    · have := hout i (by omega); exact ⟨by linarith, by linarith⟩
  have hK : ∑ i, K1 ‖y i‖ ≤ ∑ i, G ‖y i‖ := sum_le_sum fun i _ => K1_le_G (hnorm i).1
  linarith

/-- **Row 10 of Table 4**: `Σ K₁ < 24 - 0.0013389` for `q ∈ [2.4, 2.42]`, `p ≥ 2.115246`. -/
theorem rowbound10 (C : BentCert aSl (vSl (121/50 : ℝ)) (dSl Jw 0 (121/50 : ℝ)) 0 (204821/500000 : ℝ)) (y : Fin 26 → E4) (hsep : Sep 2 y)
    (hin : ∀ i : Fin 26, i.val < 24 → 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.11525)
    (hout : ∀ i : Fin 26, 24 ≤ i.val → 2.115246 ≤ ‖y i‖ ∧ ‖y i‖ ≤ (121/50 : ℝ)) (hq : (12/5 : ℝ) ≤ ‖y i25‖) :
    ∑ i, K1 ‖y i‖ < 24 - (13389/10000000 : ℝ) := by
  have key := slice_floor2624 Jw Jw_convexOn Jw_antitoneOn Jw_continuous (12/5 : ℝ) (121/50 : ℝ) (204821/500000 : ℝ) (13389/10000000 : ℝ) (55757100/137457403 : ℝ) (1672713/2330324 : ℝ) (by norm_num) (by norm_num) (by norm_num) dSl_row10_0 dSl_row10_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) C vb_row10 y hsep hin hout hq
  have hnorm : ∀ i : Fin 26, 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.64 := fun i => by
    by_cases h : i.val < 24
    · exact ⟨(hin i h).1, by linarith [(hin i h).2]⟩
    · have := hout i (by omega); exact ⟨by linarith, by linarith⟩
  have hK : ∑ i, K1 ‖y i‖ ≤ ∑ i, Jw ‖y i‖ := sum_le_sum fun i _ => K1_le_Jw (hnorm i).1 (hnorm i).2
  linarith

/-- **Row 11 of Table 4**: `Σ K₁ < 24 - 0.00008` for `q ∈ [2.420, 2.430]`, `p ≥ 2.250`. -/
theorem rowbound11 (C : BentCert aSl (vSl (243/100 : ℝ)) (dSl K0w (1/12500 : ℝ) (243/100 : ℝ)) (247413/1000000 : ℝ) (10743/25000 : ℝ))
    (y : Fin 26 → E4) (hsep : Sep 2 y) (hin : ∀ i : Fin 26, i.val < 24 → 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.11525)
    (hout : ∀ i : Fin 26, 24 ≤ i.val → (9/4 : ℝ) ≤ ‖y i‖ ∧ ‖y i‖ ≤ (243/100 : ℝ)) (hq : (121/50 : ℝ) ≤ ‖y i25‖) :
    ∑ i, K1 ‖y i‖ < 24 - (1/12500 : ℝ) := by
  have key := slice_loss K0w K0w_convexOn K0w_antitoneOn K0w_two (121/50 : ℝ) (243/100 : ℝ) (9/4 : ℝ) (247413/1000000 : ℝ) (10743/25000 : ℝ) (1/12500 : ℝ) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [K0w, G, max_def]) (by norm_num [K0w, G, max_def]) (by norm_num [K0w, G, max_def]) (by norm_num [K0w, G, max_def]) (by norm_num [K0w, G, max_def])
    C y hsep hin (fun i hi => ⟨(hout i hi).1, by linarith [(hout i hi).1], (hout i hi).2⟩) hq
  have hnorm : ∀ i : Fin 26, 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.64 := fun i => by
    by_cases h : i.val < 24
    · exact ⟨(hin i h).1, by linarith [(hin i h).2]⟩
    · have := hout i (by omega); exact ⟨by linarith, by linarith⟩
  have hK : ∑ i, K1 ‖y i‖ ≤ ∑ i, K0w ‖y i‖ := sum_le_sum fun i _ => K1_le_K0w (hnorm i).1 (hnorm i).2
  linarith

/-- **Row 12 of Table 4**: `Σ K₁ < 24 - 0.00008` for `q ∈ [2.430, 2.440]`, `p ≥ 2.350`. -/
theorem rowbound12 (C : BentCert aSl (vSl (61/25 : ℝ)) (dSl K1 (1/12500 : ℝ) (61/25 : ℝ)) (371647/1000000 : ℝ) (87711/200000 : ℝ))
    (y : Fin 26 → E4) (hsep : Sep 2 y) (hin : ∀ i : Fin 26, i.val < 24 → 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.11525)
    (hout : ∀ i : Fin 26, 24 ≤ i.val → (47/20 : ℝ) ≤ ‖y i‖ ∧ ‖y i‖ ≤ (61/25 : ℝ)) (hq : (243/100 : ℝ) ≤ ‖y i25‖) :
    ∑ i, K1 ‖y i‖ < 24 - (1/12500 : ℝ) := by
  have key := slice_loss K1 K1_convexOn_Icc K1_antitoneOn_Icc K1_two (243/100 : ℝ) (61/25 : ℝ) (47/20 : ℝ) (371647/1000000 : ℝ) (87711/200000 : ℝ) (1/12500 : ℝ) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by (simp (disch := norm_num) only [K1_P']; unfold P; norm_num)) (by (simp (disch := norm_num) only [K1_P']; unfold P; norm_num)) (by (simp (disch := norm_num) only [K1_P']; unfold P; norm_num)) (by (simp (disch := norm_num) only [K1_P']; unfold P; norm_num)) (by (simp (disch := norm_num) only [K1_P']; unfold P; norm_num))
    C y hsep hin (fun i hi => ⟨(hout i hi).1, by linarith [(hout i hi).1], (hout i hi).2⟩) hq
  have hnorm : ∀ i : Fin 26, 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.64 := fun i => by
    by_cases h : i.val < 24
    · exact ⟨(hin i h).1, by linarith [(hin i h).2]⟩
    · have := hout i (by omega); exact ⟨by linarith, by linarith⟩
  have hK : ∑ i, K1 ‖y i‖ ≤ ∑ i, K1 ‖y i‖ := sum_le_sum fun i _ => le_rfl
  linarith

/-- **Row 13 of Table 4**: `Σ K₁ < 24 - 0.00008` for `q ∈ [2.440, 2.445]`, `p ≥ 2.370`. -/
theorem rowbound13 (C : BentCert aSl (vSl (489/200 : ℝ)) (dSl K1 (1/12500 : ℝ) (489/200 : ℝ)) (97717/250000 : ℝ) (111281/250000 : ℝ))
    (y : Fin 26 → E4) (hsep : Sep 2 y) (hin : ∀ i : Fin 26, i.val < 24 → 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.11525)
    (hout : ∀ i : Fin 26, 24 ≤ i.val → (237/100 : ℝ) ≤ ‖y i‖ ∧ ‖y i‖ ≤ (489/200 : ℝ)) (hq : (61/25 : ℝ) ≤ ‖y i25‖) :
    ∑ i, K1 ‖y i‖ < 24 - (1/12500 : ℝ) := by
  have key := slice_loss K1 K1_convexOn_Icc K1_antitoneOn_Icc K1_two (61/25 : ℝ) (489/200 : ℝ) (237/100 : ℝ) (97717/250000 : ℝ) (111281/250000 : ℝ) (1/12500 : ℝ) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by (simp (disch := norm_num) only [K1_P']; unfold P; norm_num)) (by (simp (disch := norm_num) only [K1_P']; unfold P; norm_num)) (by (simp (disch := norm_num) only [K1_P']; unfold P; norm_num)) (by (simp (disch := norm_num) only [K1_P']; unfold P; norm_num)) (by (simp (disch := norm_num) only [K1_P']; unfold P; norm_num))
    C y hsep hin (fun i hi => ⟨(hout i hi).1, by linarith [(hout i hi).1], (hout i hi).2⟩) hq
  have hnorm : ∀ i : Fin 26, 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.64 := fun i => by
    by_cases h : i.val < 24
    · exact ⟨(hin i h).1, by linarith [(hin i h).2]⟩
    · have := hout i (by omega); exact ⟨by linarith, by linarith⟩
  have hK : ∑ i, K1 ‖y i‖ ≤ ∑ i, K1 ‖y i‖ := sum_le_sum fun i _ => le_rfl
  linarith

end D4Packing.CasePairs
