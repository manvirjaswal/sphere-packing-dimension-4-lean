/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib.Data.Rat.Defs

/-! # The coefficients of `Pₙ` from index `8` on -/

namespace D4Packing.Scalar

noncomputable section

set_option maxHeartbeats 0

/-- The rational coefficients of `Pn 8`. -/
def q7PnCoeff8 : List ℚ := [(864 / 85085), (29236576 / 5024184165), (3057616 / 558242685), (656176 / 111648537), (105700 / 15949791), (22268 / 2953665), (746 / 89505), (58 / 6885), (1 / 153)]

/-- The rational coefficients of `Pn 9`. -/
def q7PnCoeff9 : List ℚ := [(49696 / 8083075), (564312928 / 159099165225), (59564368 / 17677685025), (12957232 / 3535537005), (2130772 / 505076715), (463916 / 93532725), (16442 / 2834325), (1426 / 218025), (13 / 1938), (1 / 190)]

/-- The rational coefficients of `Pn 10`. -/
def q7PnCoeff10 : List ℚ := [(66688 / 17782765), (2282445952 / 1050054490485), (242456512 / 116672721165), (53228608 / 23334544233), (8873008 / 3333506319), (1972304 / 617315985), (6568 / 1700595), (46408 / 10072755), (1180 / 223839), (8 / 1463), (1 / 231)]

/-- The rational coefficients of `Pn 11`. -/
def q7PnCoeff11 : List ℚ := [(59264 / 25741485), (2035075456 / 1520008947765), (217145536 / 168889883085), (47975104 / 33777976617), (8071264 / 4825425231), (1818752 / 893597265), (68024 / 27078705), (587152 / 189550935), (31595 / 8424486), (239 / 55062), (79 / 17388), (1 / 276)]

end

end D4Packing.Scalar
