/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq24Poly
import D4Packing.Flags.Scalar.Coeffs24G2.Data20

/-! # The rows of `q4G2` from index `20` on -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q4G2Coeff20_eq : g2row 20 = q4G2Coeff20 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q4G2Coeff21_eq : g2row 21 = q4G2Coeff21 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q4G2Coeff22_eq : g2row 22 = q4G2Coeff22 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q4G2Coeff23_eq : g2row 23 = q4G2Coeff23 := by decide +kernel

end D4Packing.Scalar
