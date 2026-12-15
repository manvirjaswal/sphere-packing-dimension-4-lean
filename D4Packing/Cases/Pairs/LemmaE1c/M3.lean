/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.LemmaE1c.M3Band0
import D4Packing.Cases.Pairs.LemmaE1c.M3Band1
import D4Packing.Cases.Pairs.LemmaE1c.M3Band2

/-!
# Lemma E.1 (c), `m = 3`: the vertex comparison

The theorem `Vertex23Check 1 2.455 0.284066 0.039` (rung `k = 1`, `m = 3` outer points) of the proof of
Lemma E.1 (c), assembled from the bands `M3Band0.lean`, …, `M3Band2.lean`; written by a program.
The `1` in its names is the rung `k = m − 2`.
-/

namespace D4Packing.CasePairs
namespace V23

open D4Packing.PackingBounds Real D4Packing.Cases

set_option maxHeartbeats 0 in
/-- **The vertex comparison of Lemma E.1 (c), rung 1, as a theorem.** -/
theorem vertex23_1 : Vertex23Check 1 2.455 0.284066 0.039 := by
  have eR : (2.455 : ℝ) = ((2455 : ℕ) : ℝ) / 1000 := by norm_num
  have ed : (0.284066 : ℝ) = ((284066 : ℕ) : ℝ) / 1000000 := by norm_num
  have ee : (0.039 : ℝ) = ((39 / 1000 : ℚ) : ℝ) := by norm_num
  refine ⟨by norm_num, fun j hj hband x hx => ?_⟩
  rw [eR, ed] at hx
  rw [ee]
  have hpos : 0 < 1 - K1 2.11525 := by rw [K1_P' (by norm_num) (by norm_num)]; norm_num [P]
  have hj : j < 3 := by
    by_contra h; push Not at h
    have h3 : ((3 : ℕ) : ℝ) ≤ j := by exact_mod_cast h
    have key : ((3 : ℕ) : ℝ) * (1 - K1 2.11525) > ((1 : ℕ) + 2 : ℝ) * K1 2.115246 - 1 + 0.1 := by
      rw [K1_P' (by norm_num) (by norm_num), K1_P' (by norm_num) (by norm_num)]; norm_num [P]
    nlinarith [mul_le_mul_of_nonneg_right h3 hpos.le]
  interval_cases j
  · exact band_1_0 x hx
  · exact band_1_1 x hx
  · exact band_1_2 x hx

end V23
end D4Packing.CasePairs
