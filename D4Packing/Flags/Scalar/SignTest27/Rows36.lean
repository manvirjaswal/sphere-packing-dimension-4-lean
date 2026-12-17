/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq27FromF0001
import D4Packing.Flags.Scalar.SignTest27.Data36

/-! # The coefficients of `Pₙ` from index `36` on -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q7PnCoeff36_eq : Pn 36 = q7PnCoeff36 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q7PnCoeff37_eq : Pn 37 = q7PnCoeff37 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q7PnCoeff38_eq : Pn 38 = q7PnCoeff38 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q7PnCoeff39_eq : Pn 39 = q7PnCoeff39 := by decide +kernel

end D4Packing.Scalar
