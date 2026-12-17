/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Coeffs24Slices
import D4Packing.Flags.Scalar.Data24

import D4Packing.Flags.Scalar.Coeffs24G2.Rows

/-!
# The data of `q4R2hi`, rows 14–20

`dR2hi · q4R2hi` has integer coefficients in the rows 14–20, and they are those of `data_q4R2hi`; by
kernel reduction.
-/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
private theorem q4d_R2hi_row14 : okD dR2hi ((q4R2hi.drop 14).take 1) ((data_q4R2hi.drop 14).take 1) = true := by
  rw [q4R2hi, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R2hi_row15 : okD dR2hi ((q4R2hi.drop 15).take 1) ((data_q4R2hi.drop 15).take 1) = true := by
  rw [q4R2hi, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R2hi_row16 : okD dR2hi ((q4R2hi.drop 16).take 1) ((data_q4R2hi.drop 16).take 1) = true := by
  rw [q4R2hi, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R2hi_row17 : okD dR2hi ((q4R2hi.drop 17).take 1) ((data_q4R2hi.drop 17).take 1) = true := by
  rw [q4R2hi, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R2hi_row18 : okD dR2hi ((q4R2hi.drop 18).take 1) ((data_q4R2hi.drop 18).take 1) = true := by
  rw [q4R2hi, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R2hi_row19 : okD dR2hi ((q4R2hi.drop 19).take 1) ((data_q4R2hi.drop 19).take 1) = true := by
  rw [q4R2hi, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R2hi_row20 : okD dR2hi ((q4R2hi.drop 20).take 1) ((data_q4R2hi.drop 20).take 1) = true := by
  rw [q4R2hi, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
/-- The rows 14–20 of `dR2hi · q4R2hi` are integers, those of `data_q4R2hi`. -/
theorem q4d_R2hi_part3 :
    okD dR2hi ((q4R2hi.drop 14).take 7) ((data_q4R2hi.drop 14).take 7) = true :=
  okD_take_next 14 6 15 rfl q4d_R2hi_row14 <|
    okD_take_next 15 5 16 rfl q4d_R2hi_row15 <|
    okD_take_next 16 4 17 rfl q4d_R2hi_row16 <|
    okD_take_next 17 3 18 rfl q4d_R2hi_row17 <|
    okD_take_next 18 2 19 rfl q4d_R2hi_row18 <|
    okD_take_next 19 1 20 rfl q4d_R2hi_row19 <|
    q4d_R2hi_row20

end D4Packing.Scalar
