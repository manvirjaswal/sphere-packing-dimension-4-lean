/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq24Poly
import D4Packing.Flags.Scalar.Coeffs24G2.Data12

/-! # The rows of `q4G2` from index `12` on -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q4G2Coeff12_eq : g2row 12 = q4G2Coeff12 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q4G2Coeff13_eq : g2row 13 = q4G2Coeff13 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q4G2Coeff14_eq : g2row 14 = q4G2Coeff14 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q4G2Coeff15_eq : g2row 15 = q4G2Coeff15 := by decide +kernel

end D4Packing.Scalar
