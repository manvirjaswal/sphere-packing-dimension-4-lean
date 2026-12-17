/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Data26
import D4Packing.Flags.Scalar.SignTest26.RightData

/-! # Rows of the translated integer polynomial of (2.6) -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q6RightRows_eq_32 :
    ((hxR polyQ6Z).drop 32).take 4 = (q6RightCoefficients.drop 32).take 4 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem q6RightRows_eq_36 :
    ((hxR polyQ6Z).drop 36).take 4 = (q6RightCoefficients.drop 36).take 4 := by
  decide +kernel

end D4Packing.Scalar
