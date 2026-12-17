/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest26.Coefficients

import D4Packing.Flags.Scalar.SignTest26.CheckSign

/-!
# The sign test of the polynomial of (2.6)

The polynomial `Q6` of (2.6) is nonnegative on the unit square: the integer data `polyQ6Z` equal
`denL Q6 · Q6`, computed from the definitions, and pass the sign test of Appendix A.5. Both are
decided by kernel reduction.
-/

namespace D4Packing.Scalar

/-- The rows of `GtFull` beyond the 42nd vanish, so that `Gt` loses nothing. -/
theorem gtRest : GtRest = true := by
  rw [GtRest, GtFull, G2_eq_hornRange, q6Horner_eq_0]
  decide +kernel

set_option maxHeartbeats 0 in
/-- The integer data `polyQ6Z` are `denL Q6 · Q6`, with integer entries. -/
theorem q6data : (decide (0 < denL Q6) && intOK (denL Q6) Q6 &&
    (toZ2 (denL Q6) Q6 == polyQ6Z)) = true := by
  rw [q6Coefficients_eq]
  decide +kernel

set_option maxHeartbeats 0 in
/-- The sign test of Appendix A.5 on `polyQ6Z`, with up to eight halvings, alternately in each
variable. -/
theorem q6z : chk2 8 true polyQ6Z = true := q6Sign_ok

/-- The polynomial of (2.6) is nonnegative on `[0, 1]²`, by the sign test of Appendix A.5. -/
theorem q6pos (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 :
    y ≤ 1) : 0 ≤ ev2q Q6 x y := by
  have h := q6data
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hD, hok⟩, heq⟩ := h
  have := chk2_sound 8 true _ q6z x y hx0 hx1 hy0 hy1
  rw [← heq, ev2_toZ2 _ _ hok] at this
  have hD' : (0 : ℝ) < (denL Q6 : ℝ) := by exact_mod_cast hD
  exact (mul_nonneg_iff_of_pos_left hD').mp this

end D4Packing.Scalar
