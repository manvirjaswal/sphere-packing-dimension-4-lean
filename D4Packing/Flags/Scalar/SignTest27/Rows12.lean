/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq27FromF0001
import D4Packing.Flags.Scalar.SignTest27.Data12

/-! # The coefficients of `Pₙ` from index `12` on -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q7PnCoeff12_eq : Pn 12 = q7PnCoeff12 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q7PnCoeff13_eq : Pn 13 = q7PnCoeff13 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q7PnCoeff14_eq : Pn 14 = q7PnCoeff14 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q7PnCoeff15_eq : Pn 15 = q7PnCoeff15 := by decide +kernel

end D4Packing.Scalar
