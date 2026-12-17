/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Coeffs24Slices
import D4Packing.Flags.Scalar.Data24

import D4Packing.Flags.Scalar.Coeffs24G2.Rows

/-!
# The data of `q4R1hi`, rows 7–13

`dR1hi · q4R1hi` has integer coefficients in the rows 7–13, and they are those of `data_q4R1hi`; by
kernel reduction.
-/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
private theorem q4d_R1hi_row7 : okD dR1hi ((q4R1hi.drop 7).take 1) ((data_q4R1hi.drop 7).take 1) = true := by
  rw [q4R1hi, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R1hi_row8 : okD dR1hi ((q4R1hi.drop 8).take 1) ((data_q4R1hi.drop 8).take 1) = true := by
  rw [q4R1hi, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R1hi_row9 : okD dR1hi ((q4R1hi.drop 9).take 1) ((data_q4R1hi.drop 9).take 1) = true := by
  rw [q4R1hi, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R1hi_row10 : okD dR1hi ((q4R1hi.drop 10).take 1) ((data_q4R1hi.drop 10).take 1) = true := by
  rw [q4R1hi, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R1hi_row11 : okD dR1hi ((q4R1hi.drop 11).take 1) ((data_q4R1hi.drop 11).take 1) = true := by
  rw [q4R1hi, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R1hi_row12 : okD dR1hi ((q4R1hi.drop 12).take 1) ((data_q4R1hi.drop 12).take 1) = true := by
  rw [q4R1hi, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R1hi_row13 : okD dR1hi ((q4R1hi.drop 13).take 1) ((data_q4R1hi.drop 13).take 1) = true := by
  rw [q4R1hi, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
/-- The rows 7–13 of `dR1hi · q4R1hi` are integers, those of `data_q4R1hi`. -/
theorem q4d_R1hi_part2 :
    okD dR1hi ((q4R1hi.drop 7).take 7) ((data_q4R1hi.drop 7).take 7) = true :=
  okD_take_next 7 6 8 rfl q4d_R1hi_row7 <|
    okD_take_next 8 5 9 rfl q4d_R1hi_row8 <|
    okD_take_next 9 4 10 rfl q4d_R1hi_row9 <|
    okD_take_next 10 3 11 rfl q4d_R1hi_row10 <|
    okD_take_next 11 2 12 rfl q4d_R1hi_row11 <|
    okD_take_next 12 1 13 rfl q4d_R1hi_row12 <|
    q4d_R1hi_row13

end D4Packing.Scalar
