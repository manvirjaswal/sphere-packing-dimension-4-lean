/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq27FromF0001
import D4Packing.Flags.Scalar.SignTest27.Data4

/-! # The coefficients of `Pₙ` from index `4` on -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q7PnCoeff4_eq : Pn 4 = q7PnCoeff4 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q7PnCoeff5_eq : Pn 5 = q7PnCoeff5 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q7PnCoeff6_eq : Pn 6 = q7PnCoeff6 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q7PnCoeff7_eq : Pn 7 = q7PnCoeff7 := by decide +kernel

end D4Packing.Scalar
