/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq24Ranges
import D4Packing.Flags.Scalar.Data24

import D4Packing.Flags.Scalar.Coeffs24G2.Rows

/-!
# The data of the polynomial `q4G2` of (2.4)

The integer data `data_q4G2` are `denL q4G2 · q4G2`, computed from the definitions by kernel
reduction.
-/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
/-- The integer data `data_q4G2` are `denL q4G2 · q4G2`, with integer entries. -/
theorem q4d_G2 : q4data q4G2 data_q4G2 = true := by
  rw [q4G2, q4G2Coeffs_eq]
  decide +kernel

end D4Packing.Scalar
