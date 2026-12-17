/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq24Poly
import D4Packing.Flags.Scalar.Coeffs24G2.Data4

/-! # The rows of `q4G2` from index `4` on -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q4G2Coeff4_eq : g2row 4 = q4G2Coeff4 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q4G2Coeff5_eq : g2row 5 = q4G2Coeff5 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q4G2Coeff6_eq : g2row 6 = q4G2Coeff6 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q4G2Coeff7_eq : g2row 7 = q4G2Coeff7 := by decide +kernel

end D4Packing.Scalar
