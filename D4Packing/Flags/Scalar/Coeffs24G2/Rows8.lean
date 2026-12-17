/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq24Poly
import D4Packing.Flags.Scalar.Coeffs24G2.Data8

/-! # The rows of `q4G2` from index `8` on -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q4G2Coeff8_eq : g2row 8 = q4G2Coeff8 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q4G2Coeff9_eq : g2row 9 = q4G2Coeff9 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q4G2Coeff10_eq : g2row 10 = q4G2Coeff10 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q4G2Coeff11_eq : g2row 11 = q4G2Coeff11 := by decide +kernel

end D4Packing.Scalar
