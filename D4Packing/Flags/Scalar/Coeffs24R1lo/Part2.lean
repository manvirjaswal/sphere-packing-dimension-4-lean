/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Coeffs24Slices
import D4Packing.Flags.Scalar.Data24

import D4Packing.Flags.Scalar.Coeffs24G2.Rows

/-!
# The data of `q4R1lo`, rows 7–13

`dR1lo · q4R1lo` has integer coefficients in the rows 7–13, and they are those of `data_q4R1lo`; by
kernel reduction.
-/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
private theorem q4d_R1lo_row7 : okD dR1lo ((q4R1lo.drop 7).take 1) ((data_q4R1lo.drop 7).take 1) = true := by
  rw [q4R1lo, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R1lo_row8 : okD dR1lo ((q4R1lo.drop 8).take 1) ((data_q4R1lo.drop 8).take 1) = true := by
  rw [q4R1lo, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R1lo_row9 : okD dR1lo ((q4R1lo.drop 9).take 1) ((data_q4R1lo.drop 9).take 1) = true := by
  rw [q4R1lo, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R1lo_row10 : okD dR1lo ((q4R1lo.drop 10).take 1) ((data_q4R1lo.drop 10).take 1) = true := by
  rw [q4R1lo, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R1lo_row11 : okD dR1lo ((q4R1lo.drop 11).take 1) ((data_q4R1lo.drop 11).take 1) = true := by
  rw [q4R1lo, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R1lo_row12 : okD dR1lo ((q4R1lo.drop 12).take 1) ((data_q4R1lo.drop 12).take 1) = true := by
  rw [q4R1lo, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R1lo_row13 : okD dR1lo ((q4R1lo.drop 13).take 1) ((data_q4R1lo.drop 13).take 1) = true := by
  rw [q4R1lo, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
/-- The rows 7–13 of `dR1lo · q4R1lo` are integers, those of `data_q4R1lo`. -/
theorem q4d_R1lo_part2 :
    okD dR1lo ((q4R1lo.drop 7).take 7) ((data_q4R1lo.drop 7).take 7) = true :=
  okD_take_next 7 6 8 rfl q4d_R1lo_row7 <|
    okD_take_next 8 5 9 rfl q4d_R1lo_row8 <|
    okD_take_next 9 4 10 rfl q4d_R1lo_row9 <|
    okD_take_next 10 3 11 rfl q4d_R1lo_row10 <|
    okD_take_next 11 2 12 rfl q4d_R1lo_row11 <|
    okD_take_next 12 1 13 rfl q4d_R1lo_row12 <|
    q4d_R1lo_row13

end D4Packing.Scalar
