/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq24Poly
import D4Packing.Flags.Scalar.Coeffs24G2.Data32

/-! # The rows of `q4G2` from index `32` on -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q4G2Coeff32_eq : g2row 32 = q4G2Coeff32 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q4G2Coeff33_eq : g2row 33 = q4G2Coeff33 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q4G2Coeff34_eq : g2row 34 = q4G2Coeff34 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q4G2Coeff35_eq : g2row 35 = q4G2Coeff35 := by decide +kernel

end D4Packing.Scalar
