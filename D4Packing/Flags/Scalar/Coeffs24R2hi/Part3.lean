/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq24Ranges
import D4Packing.Flags.Scalar.Data24

/-!
# The data of `q4R2hi`, rows 14–20

`dR2hi · q4R2hi` has integer coefficients in the rows 14–20, and they are those of `data_q4R2hi`; by
kernel reduction.
-/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
/-- The rows 14–20 of `dR2hi · q4R2hi` are integers, those of `data_q4R2hi`. -/
theorem q4d_R2hi_part3 :
    okD dR2hi ((q4R2hi.drop 14).take 7) ((data_q4R2hi.drop 14).take 7) = true := by
  decide +kernel

end D4Packing.Scalar
