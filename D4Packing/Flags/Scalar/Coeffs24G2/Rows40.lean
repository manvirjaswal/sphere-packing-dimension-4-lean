/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq24Poly
import D4Packing.Flags.Scalar.Coeffs24G2.Data40

/-! # The rows of `q4G2` from index `40` on -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q4G2Coeff40_eq : g2row 40 = q4G2Coeff40 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q4G2Coeff41_eq : g2row 41 = q4G2Coeff41 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q4G2Coeff42_eq : g2row 42 = q4G2Coeff42 := by decide +kernel

end D4Packing.Scalar
