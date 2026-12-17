/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Coeffs24Slices
import D4Packing.Flags.Scalar.Data24

import D4Packing.Flags.Scalar.Coeffs24G2.Rows

/-!
# The data of `q4R1lo`, rows 21–27

`dR1lo · q4R1lo` has integer coefficients in the rows 21–27, and they are those of `data_q4R1lo`; by
kernel reduction.
-/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
private theorem q4d_R1lo_row21 : okD dR1lo ((q4R1lo.drop 21).take 1) ((data_q4R1lo.drop 21).take 1) = true := by
  rw [q4R1lo, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R1lo_row22 : okD dR1lo ((q4R1lo.drop 22).take 1) ((data_q4R1lo.drop 22).take 1) = true := by
  rw [q4R1lo, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R1lo_row23 : okD dR1lo ((q4R1lo.drop 23).take 1) ((data_q4R1lo.drop 23).take 1) = true := by
  rw [q4R1lo, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R1lo_row24 : okD dR1lo ((q4R1lo.drop 24).take 1) ((data_q4R1lo.drop 24).take 1) = true := by
  rw [q4R1lo, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R1lo_row25 : okD dR1lo ((q4R1lo.drop 25).take 1) ((data_q4R1lo.drop 25).take 1) = true := by
  rw [q4R1lo, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R1lo_row26 : okD dR1lo ((q4R1lo.drop 26).take 1) ((data_q4R1lo.drop 26).take 1) = true := by
  rw [q4R1lo, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R1lo_row27 : okD dR1lo ((q4R1lo.drop 27).take 1) ((data_q4R1lo.drop 27).take 1) = true := by
  rw [q4R1lo, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
/-- The rows 21–27 of `dR1lo · q4R1lo` are integers, those of `data_q4R1lo`. -/
theorem q4d_R1lo_part4 :
    okD dR1lo ((q4R1lo.drop 21).take 7) ((data_q4R1lo.drop 21).take 7) = true :=
  okD_take_next 21 6 22 rfl q4d_R1lo_row21 <|
    okD_take_next 22 5 23 rfl q4d_R1lo_row22 <|
    okD_take_next 23 4 24 rfl q4d_R1lo_row23 <|
    okD_take_next 24 3 25 rfl q4d_R1lo_row24 <|
    okD_take_next 25 2 26 rfl q4d_R1lo_row25 <|
    okD_take_next 26 1 27 rfl q4d_R1lo_row26 <|
    q4d_R1lo_row27

end D4Packing.Scalar
