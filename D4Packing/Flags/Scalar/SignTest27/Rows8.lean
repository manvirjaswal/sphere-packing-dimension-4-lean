/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq27FromF0001
import D4Packing.Flags.Scalar.SignTest27.Data8

/-! # The coefficients of `Pₙ` from index `8` on -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q7PnCoeff8_eq : Pn 8 = q7PnCoeff8 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q7PnCoeff9_eq : Pn 9 = q7PnCoeff9 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q7PnCoeff10_eq : Pn 10 = q7PnCoeff10 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q7PnCoeff11_eq : Pn 11 = q7PnCoeff11 := by decide +kernel

end D4Packing.Scalar
