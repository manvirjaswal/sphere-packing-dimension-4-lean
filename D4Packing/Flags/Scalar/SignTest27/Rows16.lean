/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq27FromF0001
import D4Packing.Flags.Scalar.SignTest27.Data16

/-! # The coefficients of `Pₙ` from index `16` on -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q7PnCoeff16_eq : Pn 16 = q7PnCoeff16 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q7PnCoeff17_eq : Pn 17 = q7PnCoeff17 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q7PnCoeff18_eq : Pn 18 = q7PnCoeff18 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q7PnCoeff19_eq : Pn 19 = q7PnCoeff19 := by decide +kernel

end D4Packing.Scalar
