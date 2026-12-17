/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq27FromF0001
import D4Packing.Flags.Scalar.SignTest27.Data20

/-! # The coefficients of `Pₙ` from index `20` on -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q7PnCoeff20_eq : Pn 20 = q7PnCoeff20 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q7PnCoeff21_eq : Pn 21 = q7PnCoeff21 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q7PnCoeff22_eq : Pn 22 = q7PnCoeff22 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q7PnCoeff23_eq : Pn 23 = q7PnCoeff23 := by decide +kernel

end D4Packing.Scalar
