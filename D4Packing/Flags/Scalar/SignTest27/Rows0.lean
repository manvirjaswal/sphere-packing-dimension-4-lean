/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq27FromF0001
import D4Packing.Flags.Scalar.SignTest27.Data0

/-! # The coefficients of `Pₙ` from index `0` on -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q7PnCoeff0_eq : Pn 0 = q7PnCoeff0 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q7PnCoeff1_eq : Pn 1 = q7PnCoeff1 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q7PnCoeff2_eq : Pn 2 = q7PnCoeff2 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q7PnCoeff3_eq : Pn 3 = q7PnCoeff3 := by decide +kernel

end D4Packing.Scalar
