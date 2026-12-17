/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Coeffs24Slices
import D4Packing.Flags.Scalar.Data24

import D4Packing.Flags.Scalar.Coeffs24G2.Rows

/-!
# The data of `q4R1hi`, rows 21–27

`dR1hi · q4R1hi` has integer coefficients in the rows 21–27, and they are those of `data_q4R1hi`; by
kernel reduction.
-/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
private theorem q4d_R1hi_row21 : okD dR1hi ((q4R1hi.drop 21).take 1) ((data_q4R1hi.drop 21).take 1) = true := by
  rw [q4R1hi, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R1hi_row22 : okD dR1hi ((q4R1hi.drop 22).take 1) ((data_q4R1hi.drop 22).take 1) = true := by
  rw [q4R1hi, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R1hi_row23 : okD dR1hi ((q4R1hi.drop 23).take 1) ((data_q4R1hi.drop 23).take 1) = true := by
  rw [q4R1hi, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R1hi_row24 : okD dR1hi ((q4R1hi.drop 24).take 1) ((data_q4R1hi.drop 24).take 1) = true := by
  rw [q4R1hi, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R1hi_row25 : okD dR1hi ((q4R1hi.drop 25).take 1) ((data_q4R1hi.drop 25).take 1) = true := by
  rw [q4R1hi, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R1hi_row26 : okD dR1hi ((q4R1hi.drop 26).take 1) ((data_q4R1hi.drop 26).take 1) = true := by
  rw [q4R1hi, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R1hi_row27 : okD dR1hi ((q4R1hi.drop 27).take 1) ((data_q4R1hi.drop 27).take 1) = true := by
  rw [q4R1hi, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
/-- The rows 21–27 of `dR1hi · q4R1hi` are integers, those of `data_q4R1hi`. -/
theorem q4d_R1hi_part4 :
    okD dR1hi ((q4R1hi.drop 21).take 7) ((data_q4R1hi.drop 21).take 7) = true :=
  okD_take_next 21 6 22 rfl q4d_R1hi_row21 <|
    okD_take_next 22 5 23 rfl q4d_R1hi_row22 <|
    okD_take_next 23 4 24 rfl q4d_R1hi_row23 <|
    okD_take_next 24 3 25 rfl q4d_R1hi_row24 <|
    okD_take_next 25 2 26 rfl q4d_R1hi_row25 <|
    okD_take_next 26 1 27 rfl q4d_R1hi_row26 <|
    q4d_R1hi_row27

end D4Packing.Scalar
