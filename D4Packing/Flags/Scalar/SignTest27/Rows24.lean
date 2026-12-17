/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq27FromF0001
import D4Packing.Flags.Scalar.SignTest27.Data24

/-! # The coefficients of `Pₙ` from index `24` on -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q7PnCoeff24_eq : Pn 24 = q7PnCoeff24 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q7PnCoeff25_eq : Pn 25 = q7PnCoeff25 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q7PnCoeff26_eq : Pn 26 = q7PnCoeff26 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q7PnCoeff27_eq : Pn 27 = q7PnCoeff27 := by decide +kernel

end D4Packing.Scalar
