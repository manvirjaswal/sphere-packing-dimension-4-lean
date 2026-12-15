/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.LemmaE1c.M6Band0
import D4Packing.Cases.Pairs.LemmaE1c.M6Band1
import D4Packing.Cases.Pairs.LemmaE1c.M6Band2
import D4Packing.Cases.Pairs.LemmaE1c.M6Band3
import D4Packing.Cases.Pairs.LemmaE1c.M6Band4
import D4Packing.Cases.Pairs.LemmaE1c.M6Band5
import D4Packing.Cases.Pairs.LemmaE1c.M6Band6
import D4Packing.Cases.Pairs.LemmaE1c.M6Band7

/-!
# Lemma E.1 (c), `m = 6`: the vertex comparison

The theorem `Vertex23Check 4 2.556 1.016693 0.0054` (rung `k = 4`, `m = 6` outer points) of the proof of
Lemma E.1 (c), assembled from the bands `M6Band0.lean`, …, `M6Band7.lean`; written by a program.
The `4` in its names is the rung `k = m − 2`.
-/

namespace D4Packing.CasePairs
namespace V23

open D4Packing.PackingBounds Real D4Packing.Cases

set_option maxHeartbeats 0 in
/-- **The vertex comparison of Lemma E.1 (c), rung 4, as a theorem.** -/
theorem vertex23_4 : Vertex23Check 4 2.556 1.016693 0.0054 := by
  have eR : (2.556 : ℝ) = ((2556 : ℕ) : ℝ) / 1000 := by norm_num
  have ed : (1.016693 : ℝ) = ((1016693 : ℕ) : ℝ) / 1000000 := by norm_num
  have ee : (0.0054 : ℝ) = ((27 / 5000 : ℚ) : ℝ) := by norm_num
  refine ⟨by norm_num, fun j hj hband x hx => ?_⟩
  rw [eR, ed] at hx
  rw [ee]
  have hpos : 0 < 1 - K1 2.11525 := by rw [K1_P' (by norm_num) (by norm_num)]; norm_num [P]
  have hj : j < 8 := by
    by_contra h; push Not at h
    have h3 : ((8 : ℕ) : ℝ) ≤ j := by exact_mod_cast h
    have key : ((8 : ℕ) : ℝ) * (1 - K1 2.11525) > ((4 : ℕ) + 2 : ℝ) * K1 2.115246 - 1 + 0.1 := by
      rw [K1_P' (by norm_num) (by norm_num), K1_P' (by norm_num) (by norm_num)]; norm_num [P]
    nlinarith [mul_le_mul_of_nonneg_right h3 hpos.le]
  interval_cases j
  · exact band_4_0 x hx
  · exact band_4_1 x hx
  · exact band_4_2 x hx
  · exact band_4_3 x hx
  · exact band_4_4 x hx
  · exact band_4_5 x hx
  · exact band_4_6 x hx
  · exact band_4_7 x hx

end V23
end D4Packing.CasePairs
