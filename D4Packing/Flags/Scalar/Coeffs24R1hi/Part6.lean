/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq24Ranges
import D4Packing.Flags.Scalar.Data24

/-!
# The data of `q4R1hi`, rows 35–42

`dR1hi · q4R1hi` has integer coefficients in the rows 35–42, and they are those of `data_q4R1hi`; by
kernel reduction.
-/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
/-- The rows 35–42 of `dR1hi · q4R1hi` are integers, those of `data_q4R1hi`. -/
theorem q4d_R1hi_part6 :
    okD dR1hi (q4R1hi.drop 35) (data_q4R1hi.drop 35) = true := by
  decide +kernel

end D4Packing.Scalar
