/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq24Poly
import D4Packing.Flags.Scalar.Coeffs24G2.Data24

/-! # The rows of `q4G2` from index `24` on -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q4G2Coeff24_eq : g2row 24 = q4G2Coeff24 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q4G2Coeff25_eq : g2row 25 = q4G2Coeff25 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q4G2Coeff26_eq : g2row 26 = q4G2Coeff26 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q4G2Coeff27_eq : g2row 27 = q4G2Coeff27 := by decide +kernel

end D4Packing.Scalar
