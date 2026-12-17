/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq27FromF0001
import D4Packing.Flags.Scalar.SignTest27.Data40

/-! # The coefficients of `Pₙ` from index `40` on -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q7PnCoeff40_eq : Pn 40 = q7PnCoeff40 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q7PnCoeff41_eq : Pn 41 = q7PnCoeff41 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q7PnCoeff42_eq : Pn 42 = q7PnCoeff42 := by decide +kernel

end D4Packing.Scalar
