/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq24Poly
import D4Packing.Flags.Scalar.Coeffs24G2.Data16

/-! # The rows of `q4G2` from index `16` on -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q4G2Coeff16_eq : g2row 16 = q4G2Coeff16 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q4G2Coeff17_eq : g2row 17 = q4G2Coeff17 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q4G2Coeff18_eq : g2row 18 = q4G2Coeff18 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q4G2Coeff19_eq : g2row 19 = q4G2Coeff19 := by decide +kernel

end D4Packing.Scalar
