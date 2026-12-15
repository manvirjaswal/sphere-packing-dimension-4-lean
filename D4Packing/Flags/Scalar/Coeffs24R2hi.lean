/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Coeffs24R2hi.Part1
import D4Packing.Flags.Scalar.Coeffs24R2hi.Part2
import D4Packing.Flags.Scalar.Coeffs24R2hi.Part3
import D4Packing.Flags.Scalar.Coeffs24R2hi.Part4
import D4Packing.Flags.Scalar.Coeffs24R2hi.Part5
import D4Packing.Flags.Scalar.Coeffs24R2hi.Part6

/-!
# The data of the polynomial `q4R2hi` of (2.4)

The integer data `data_q4R2hi` are `dR2hi · q4R2hi`, from the six pieces of rows `Part1`–`Part6`.
-/

namespace D4Packing.Scalar

/-- The integer data `data_q4R2hi` are `dR2hi · q4R2hi`, with integer entries. -/
theorem q4d_R2hi : okD dR2hi q4R2hi data_q4R2hi = true := by
  have h := okD_drop 0 7 7 rfl q4d_R2hi_part1 <| okD_drop 7 7 14 rfl q4d_R2hi_part2 <|
    okD_drop 14 7 21 rfl q4d_R2hi_part3 <| okD_drop 21 7 28 rfl q4d_R2hi_part4 <|
    okD_drop 28 7 35 rfl q4d_R2hi_part5 q4d_R2hi_part6
  simpa only [List.drop_zero] using h

end D4Packing.Scalar
