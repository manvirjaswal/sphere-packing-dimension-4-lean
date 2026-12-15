/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.LemmaE1c.M8Band0
import D4Packing.Cases.Pairs.LemmaE1c.M8Band1
import D4Packing.Cases.Pairs.LemmaE1c.M8Band2
import D4Packing.Cases.Pairs.LemmaE1c.M8Band3
import D4Packing.Cases.Pairs.LemmaE1c.M8Band4
import D4Packing.Cases.Pairs.LemmaE1c.M8Band5
import D4Packing.Cases.Pairs.LemmaE1c.M8Band6
import D4Packing.Cases.Pairs.LemmaE1c.M8Band7
import D4Packing.Cases.Pairs.LemmaE1c.M8Band8
import D4Packing.Cases.Pairs.LemmaE1c.M8Band9
import D4Packing.Cases.Pairs.LemmaE1c.M8Band10
import D4Packing.Cases.Pairs.LemmaE1c.M8Band11

/-!
# Lemma E.1 (c), `m = 8`: the vertex comparison

The theorem `Vertex23Check 6 2.566 1.535100 0.00008` (rung `k = 6`, `m = 8` outer points) of the proof of
Lemma E.1 (c), assembled from the bands `M8Band0.lean`, …, `M8Band11.lean`; written by a program.
The `6` in its names is the rung `k = m − 2`.
-/

namespace D4Packing.CasePairs
namespace V23

open D4Packing.PackingBounds Real D4Packing.Cases

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
/-- **The vertex comparison of Lemma E.1 (c), rung 6, as a theorem.** -/
theorem vertex23_6 : Vertex23Check 6 2.566 1.535100 0.00008 := by
  have eR : (2.566 : ℝ) = ((2566 : ℕ) : ℝ) / 1000 := by norm_num
  have ed : (1.535100 : ℝ) = ((1535100 : ℕ) : ℝ) / 1000000 := by norm_num
  have ee : (0.00008 : ℝ) = ((1 / 12500 : ℚ) : ℝ) := by norm_num
  refine ⟨by norm_num, fun j hj hband x hx => ?_⟩
  rw [eR, ed] at hx
  rw [ee]
  have hpos : 0 < 1 - K1 2.11525 := by rw [K1_P' (by norm_num) (by norm_num)]; norm_num [P]
  have hj : j < 12 := by
    by_contra h; push Not at h
    have h3 : ((12 : ℕ) : ℝ) ≤ j := by exact_mod_cast h
    have key : ((12 : ℕ) : ℝ) * (1 - K1 2.11525) > ((6 : ℕ) + 2 : ℝ) * K1 2.115246 - 1 + 0.1 := by
      rw [K1_P' (by norm_num) (by norm_num), K1_P' (by norm_num) (by norm_num)]; norm_num [P]
    nlinarith [mul_le_mul_of_nonneg_right h3 hpos.le]
  interval_cases j
  · exact band_6_0 x hx
  · exact band_6_1 x hx
  · exact band_6_2 x hx
  · exact band_6_3 x hx
  · exact band_6_4 x hx
  · exact band_6_5 x hx
  · exact band_6_6 x hx
  · exact band_6_7 x hx
  · exact band_6_8 x hx
  · exact band_6_9 x hx
  · exact band_6_10 x hx
  · exact band_6_11 x hx

end V23
end D4Packing.CasePairs
