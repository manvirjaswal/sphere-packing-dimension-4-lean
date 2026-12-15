/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq24Ranges
import D4Packing.Flags.Scalar.Data24

/-!
# The data of `q4R2lo`, rows 21–27

`dR2lo · q4R2lo` has integer coefficients in the rows 21–27, and they are those of `data_q4R2lo`; by
kernel reduction.
-/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
/-- The rows 21–27 of `dR2lo · q4R2lo` are integers, those of `data_q4R2lo`. -/
theorem q4d_R2lo_part4 :
    okD dR2lo ((q4R2lo.drop 21).take 7) ((data_q4R2lo.drop 21).take 7) = true := by
  decide +kernel

end D4Packing.Scalar
