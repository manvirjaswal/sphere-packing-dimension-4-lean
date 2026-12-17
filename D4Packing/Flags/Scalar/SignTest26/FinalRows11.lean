/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest26.Polynomial

/-! # A group of contiguous rows of `Q6` -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q6Rows_eq_60 :
    (q6Polynomial.drop 60).take 3 = (q6Coefficients.drop 60).take 3 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem q6Rows_eq_63 :
    (q6Polynomial.drop 63).take 3 = (q6Coefficients.drop 63).take 3 := by
  decide +kernel

end D4Packing.Scalar
