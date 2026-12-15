/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.LemmaE1c.M7Band0
import D4Packing.Cases.Pairs.LemmaE1c.M7Band1
import D4Packing.Cases.Pairs.LemmaE1c.M7Band2
import D4Packing.Cases.Pairs.LemmaE1c.M7Band3
import D4Packing.Cases.Pairs.LemmaE1c.M7Band4
import D4Packing.Cases.Pairs.LemmaE1c.M7Band5
import D4Packing.Cases.Pairs.LemmaE1c.M7Band6
import D4Packing.Cases.Pairs.LemmaE1c.M7Band7
import D4Packing.Cases.Pairs.LemmaE1c.M7Band8
import D4Packing.Cases.Pairs.LemmaE1c.M7Band9

/-!
# Lemma E.1 (c), `m = 7`: the vertex comparison

The theorem `Vertex23Check 5 2.563 1.277182 0.0025` (rung `k = 5`, `m = 7` outer points) of the proof of
Lemma E.1 (c), assembled from the bands `M7Band0.lean`, …, `M7Band9.lean`; written by a program.
The `5` in its names is the rung `k = m − 2`.
-/

namespace D4Packing.CasePairs
namespace V23

open D4Packing.PackingBounds Real D4Packing.Cases

set_option maxHeartbeats 0 in
/-- **The vertex comparison of Lemma E.1 (c), rung 5, as a theorem.** -/
theorem vertex23_5 : Vertex23Check 5 2.563 1.277182 0.0025 := by
  have eR : (2.563 : ℝ) = ((2563 : ℕ) : ℝ) / 1000 := by norm_num
  have ed : (1.277182 : ℝ) = ((1277182 : ℕ) : ℝ) / 1000000 := by norm_num
  have ee : (0.0025 : ℝ) = ((1 / 400 : ℚ) : ℝ) := by norm_num
  refine ⟨by norm_num, fun j hj hband x hx => ?_⟩
  rw [eR, ed] at hx
  rw [ee]
  have hpos : 0 < 1 - K1 2.11525 := by rw [K1_P' (by norm_num) (by norm_num)]; norm_num [P]
  have hj : j < 10 := by
    by_contra h; push Not at h
    have h3 : ((10 : ℕ) : ℝ) ≤ j := by exact_mod_cast h
    have key : ((10 : ℕ) : ℝ) * (1 - K1 2.11525) > ((5 : ℕ) + 2 : ℝ) * K1 2.115246 - 1 + 0.1 := by
      rw [K1_P' (by norm_num) (by norm_num), K1_P' (by norm_num) (by norm_num)]; norm_num [P]
    nlinarith [mul_le_mul_of_nonneg_right h3 hpos.le]
  interval_cases j
  · exact band_5_0 x hx
  · exact band_5_1 x hx
  · exact band_5_2 x hx
  · exact band_5_3 x hx
  · exact band_5_4 x hx
  · exact band_5_5 x hx
  · exact band_5_6 x hx
  · exact band_5_7 x hx
  · exact band_5_8 x hx
  · exact band_5_9 x hx

end V23
end D4Packing.CasePairs
