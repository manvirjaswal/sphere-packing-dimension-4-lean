/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib.Data.Rat.Defs

/-! # Rational coefficients at horner index `42` -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0

noncomputable section

private def rows0 : List (List ℚ) :=
  [[mkRat (300099853841823577848394430277058043415379609291935881043841400907329493218708038330078125) 985886644335397568328118656539319641178596850170841628006751101398485584424780035377168646144, 0],
   []]

/-- The tail of the Horner evaluation starting at index `42`. -/
def q6HornerData42 : List (List ℚ) := rows0

end

end D4Packing.Scalar
