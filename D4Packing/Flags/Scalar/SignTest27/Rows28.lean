/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq27FromF0001
import D4Packing.Flags.Scalar.SignTest27.Data28

/-! # The coefficients of `Pₙ` from index `28` on -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q7PnCoeff28_eq : Pn 28 = q7PnCoeff28 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q7PnCoeff29_eq : Pn 29 = q7PnCoeff29 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q7PnCoeff30_eq : Pn 30 = q7PnCoeff30 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q7PnCoeff31_eq : Pn 31 = q7PnCoeff31 := by decide +kernel

end D4Packing.Scalar
