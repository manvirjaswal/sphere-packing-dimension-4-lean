/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq24Poly
import D4Packing.Flags.Scalar.Coeffs24G2.Data0

/-! # The rows of `q4G2` from index `0` on -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q4G2Coeff0_eq : g2row 0 = q4G2Coeff0 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q4G2Coeff1_eq : g2row 1 = q4G2Coeff1 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q4G2Coeff2_eq : g2row 2 = q4G2Coeff2 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q4G2Coeff3_eq : g2row 3 = q4G2Coeff3 := by decide +kernel

end D4Packing.Scalar
