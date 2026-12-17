/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq27FromF0001
import D4Packing.Flags.Scalar.SignTest27.Data32

/-! # The coefficients of `Pₙ` from index `32` on -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q7PnCoeff32_eq : Pn 32 = q7PnCoeff32 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q7PnCoeff33_eq : Pn 33 = q7PnCoeff33 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q7PnCoeff34_eq : Pn 34 = q7PnCoeff34 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q7PnCoeff35_eq : Pn 35 = q7PnCoeff35 := by decide +kernel

end D4Packing.Scalar
