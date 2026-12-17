/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq24Poly
import D4Packing.Flags.Scalar.Coeffs24G2.Data36

/-! # The rows of `q4G2` from index `36` on -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q4G2Coeff36_eq : g2row 36 = q4G2Coeff36 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q4G2Coeff37_eq : g2row 37 = q4G2Coeff37 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q4G2Coeff38_eq : g2row 38 = q4G2Coeff38 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q4G2Coeff39_eq : g2row 39 = q4G2Coeff39 := by decide +kernel

end D4Packing.Scalar
