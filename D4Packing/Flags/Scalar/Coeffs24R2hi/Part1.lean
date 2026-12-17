/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Coeffs24Slices
import D4Packing.Flags.Scalar.Data24

import D4Packing.Flags.Scalar.Coeffs24G2.Rows

/-!
# The data of `q4R2hi`, rows 0–6

`dR2hi · q4R2hi` has integer coefficients in the rows 0–6, and they are those of `data_q4R2hi`; by
kernel reduction.
-/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
private theorem q4d_R2hi_row0 : okD dR2hi ((q4R2hi.drop 0).take 1) ((data_q4R2hi.drop 0).take 1) = true := by
  rw [q4R2hi, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R2hi_row1 : okD dR2hi ((q4R2hi.drop 1).take 1) ((data_q4R2hi.drop 1).take 1) = true := by
  rw [q4R2hi, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R2hi_row2 : okD dR2hi ((q4R2hi.drop 2).take 1) ((data_q4R2hi.drop 2).take 1) = true := by
  rw [q4R2hi, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R2hi_row3 : okD dR2hi ((q4R2hi.drop 3).take 1) ((data_q4R2hi.drop 3).take 1) = true := by
  rw [q4R2hi, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R2hi_row4 : okD dR2hi ((q4R2hi.drop 4).take 1) ((data_q4R2hi.drop 4).take 1) = true := by
  rw [q4R2hi, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R2hi_row5 : okD dR2hi ((q4R2hi.drop 5).take 1) ((data_q4R2hi.drop 5).take 1) = true := by
  rw [q4R2hi, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R2hi_row6 : okD dR2hi ((q4R2hi.drop 6).take 1) ((data_q4R2hi.drop 6).take 1) = true := by
  rw [q4R2hi, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
/-- The rows 0–6 of `dR2hi · q4R2hi` are integers, those of `data_q4R2hi`. -/
theorem q4d_R2hi_part1 :
    okD dR2hi ((q4R2hi.drop 0).take 7) ((data_q4R2hi.drop 0).take 7) = true :=
  okD_take_next 0 6 1 rfl q4d_R2hi_row0 <|
    okD_take_next 1 5 2 rfl q4d_R2hi_row1 <|
    okD_take_next 2 4 3 rfl q4d_R2hi_row2 <|
    okD_take_next 3 3 4 rfl q4d_R2hi_row3 <|
    okD_take_next 4 2 5 rfl q4d_R2hi_row4 <|
    okD_take_next 5 1 6 rfl q4d_R2hi_row5 <|
    q4d_R2hi_row6

end D4Packing.Scalar
