/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest26.Polynomial

/-! # A group of contiguous rows of `Q6` -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q6Rows_eq_30 :
    (q6Polynomial.drop 30).take 3 = (q6Coefficients.drop 30).take 3 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem q6Rows_eq_33 :
    (q6Polynomial.drop 33).take 3 = (q6Coefficients.drop 33).take 3 := by
  decide +kernel

end D4Packing.Scalar
