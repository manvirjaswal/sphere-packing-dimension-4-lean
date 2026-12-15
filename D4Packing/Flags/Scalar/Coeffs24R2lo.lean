/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Coeffs24R2lo.Part1
import D4Packing.Flags.Scalar.Coeffs24R2lo.Part2
import D4Packing.Flags.Scalar.Coeffs24R2lo.Part3
import D4Packing.Flags.Scalar.Coeffs24R2lo.Part4
import D4Packing.Flags.Scalar.Coeffs24R2lo.Part5
import D4Packing.Flags.Scalar.Coeffs24R2lo.Part6

/-!
# The data of the polynomial `q4R2lo` of (2.4)

The integer data `data_q4R2lo` are `dR2lo · q4R2lo`, from the six pieces of rows `Part1`–`Part6`.
-/

namespace D4Packing.Scalar

/-- The integer data `data_q4R2lo` are `dR2lo · q4R2lo`, with integer entries. -/
theorem q4d_R2lo : okD dR2lo q4R2lo data_q4R2lo = true := by
  have h := okD_drop 0 7 7 rfl q4d_R2lo_part1 <| okD_drop 7 7 14 rfl q4d_R2lo_part2 <|
    okD_drop 14 7 21 rfl q4d_R2lo_part3 <| okD_drop 21 7 28 rfl q4d_R2lo_part4 <|
    okD_drop 28 7 35 rfl q4d_R2lo_part5 q4d_R2lo_part6
  simpa only [List.drop_zero] using h

end D4Packing.Scalar
