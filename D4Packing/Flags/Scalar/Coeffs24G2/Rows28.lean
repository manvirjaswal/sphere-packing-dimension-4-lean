/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq24Poly
import D4Packing.Flags.Scalar.Coeffs24G2.Data28

/-! # The rows of `q4G2` from index `28` on -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q4G2Coeff28_eq : g2row 28 = q4G2Coeff28 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q4G2Coeff29_eq : g2row 29 = q4G2Coeff29 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q4G2Coeff30_eq : g2row 30 = q4G2Coeff30 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q4G2Coeff31_eq : g2row 31 = q4G2Coeff31 := by decide +kernel

end D4Packing.Scalar
