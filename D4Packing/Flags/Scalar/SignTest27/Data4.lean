/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib.Data.Rat.Defs

/-! # The coefficients of `Pₙ` from index `4` on -/

namespace D4Packing.Scalar

noncomputable section

set_option maxHeartbeats 0

/-- The rational coefficients of `Pn 4`. -/
def q7PnCoeff4 : List ℚ := [(44 / 525), (628 / 14175), (58 / 1575), (2 / 63), (1 / 45)]

/-- The rational coefficients of `Pn 5`. -/
def q7PnCoeff5 : List ℚ := [(8 / 165), (1064 / 40095), (104 / 4455), (20 / 891), (37 / 1782), (1 / 66)]

/-- The rational coefficients of `Pn 6`. -/
def q7PnCoeff6 : List ℚ := [(272 / 9555), (36976 / 2321865), (3736 / 257985), (760 / 51597), (16 / 1053), (4 / 273), (1 / 91)]

/-- The rational coefficients of `Pn 7`. -/
def q7PnCoeff7 : List ℚ := [(254 / 15015), (105086 / 10945935), (10841 / 1216215), (2279 / 243243), (1421 / 138996), (283 / 25740), (17 / 1560), (1 / 120)]

end

end D4Packing.Scalar
