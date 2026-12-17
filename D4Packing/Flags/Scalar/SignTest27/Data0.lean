/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib.Data.Rat.Defs

/-! # The coefficients of `Pₙ` from index `0` on -/

namespace D4Packing.Scalar

noncomputable section

set_option maxHeartbeats 0

/-- The rational coefficients of `Pn 0`. -/
def q7PnCoeff0 : List ℚ := [1]

/-- The rational coefficients of `Pn 1`. -/
def q7PnCoeff1 : List ℚ := [(1 / 2), (1 / 6)]

/-- The rational coefficients of `Pn 2`. -/
def q7PnCoeff2 : List ℚ := [(4 / 15), (16 / 135), (1 / 15)]

/-- The rational coefficients of `Pn 3`. -/
def q7PnCoeff3 : List ℚ := [(31 / 210), (139 / 1890), (23 / 420), (1 / 28)]

end

end D4Packing.Scalar
