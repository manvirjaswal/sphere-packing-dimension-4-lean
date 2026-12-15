/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.LemmaE1c.M5Band0
import D4Packing.Cases.Pairs.LemmaE1c.M5Band1
import D4Packing.Cases.Pairs.LemmaE1c.M5Band2
import D4Packing.Cases.Pairs.LemmaE1c.M5Band3
import D4Packing.Cases.Pairs.LemmaE1c.M5Band4
import D4Packing.Cases.Pairs.LemmaE1c.M5Band5
import D4Packing.Cases.Pairs.LemmaE1c.M5Band6

/-!
# Lemma E.1 (c), `m = 5`: the vertex comparison

The theorem `Vertex23Check 3 2.545 0.759886 0.0105` (rung `k = 3`, `m = 5` outer points) of the proof of
Lemma E.1 (c), assembled from the bands `M5Band0.lean`, …, `M5Band6.lean`; written by a program.
The `3` in its names is the rung `k = m − 2`.
-/

namespace D4Packing.CasePairs
namespace V23

open D4Packing.PackingBounds Real D4Packing.Cases

set_option maxHeartbeats 0 in
/-- **The vertex comparison of Lemma E.1 (c), rung 3, as a theorem.** -/
theorem vertex23_3 : Vertex23Check 3 2.545 0.759886 0.0105 := by
  have eR : (2.545 : ℝ) = ((2545 : ℕ) : ℝ) / 1000 := by norm_num
  have ed : (0.759886 : ℝ) = ((759886 : ℕ) : ℝ) / 1000000 := by norm_num
  have ee : (0.0105 : ℝ) = ((21 / 2000 : ℚ) : ℝ) := by norm_num
  refine ⟨by norm_num, fun j hj hband x hx => ?_⟩
  rw [eR, ed] at hx
  rw [ee]
  have hpos : 0 < 1 - K1 2.11525 := by rw [K1_P' (by norm_num) (by norm_num)]; norm_num [P]
  have hj : j < 7 := by
    by_contra h; push Not at h
    have h3 : ((7 : ℕ) : ℝ) ≤ j := by exact_mod_cast h
    have key : ((7 : ℕ) : ℝ) * (1 - K1 2.11525) > ((3 : ℕ) + 2 : ℝ) * K1 2.115246 - 1 + 0.1 := by
      rw [K1_P' (by norm_num) (by norm_num), K1_P' (by norm_num) (by norm_num)]; norm_num [P]
    nlinarith [mul_le_mul_of_nonneg_right h3 hpos.le]
  interval_cases j
  · exact band_3_0 x hx
  · exact band_3_1 x hx
  · exact band_3_2 x hx
  · exact band_3_3 x hx
  · exact band_3_4 x hx
  · exact band_3_5 x hx
  · exact band_3_6 x hx

end V23
end D4Packing.CasePairs
