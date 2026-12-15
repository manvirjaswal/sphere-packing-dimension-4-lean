/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq24Ranges
import D4Packing.Flags.Scalar.Data24

/-!
# The data of `q4R1lo`, rows 28–34

`dR1lo · q4R1lo` has integer coefficients in the rows 28–34, and they are those of `data_q4R1lo`; by
kernel reduction.
-/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
/-- The rows 28–34 of `dR1lo · q4R1lo` are integers, those of `data_q4R1lo`. -/
theorem q4d_R1lo_part5 :
    okD dR1lo ((q4R1lo.drop 28).take 7) ((data_q4R1lo.drop 28).take 7) = true := by
  decide +kernel

end D4Packing.Scalar
