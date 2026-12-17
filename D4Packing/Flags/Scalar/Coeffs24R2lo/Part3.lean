/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Coeffs24Slices
import D4Packing.Flags.Scalar.Data24

import D4Packing.Flags.Scalar.Coeffs24G2.Rows

/-!
# The data of `q4R2lo`, rows 14–20

`dR2lo · q4R2lo` has integer coefficients in the rows 14–20, and they are those of `data_q4R2lo`; by
kernel reduction.
-/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
private theorem q4d_R2lo_row14 : okD dR2lo ((q4R2lo.drop 14).take 1) ((data_q4R2lo.drop 14).take 1) = true := by
  rw [q4R2lo, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R2lo_row15 : okD dR2lo ((q4R2lo.drop 15).take 1) ((data_q4R2lo.drop 15).take 1) = true := by
  rw [q4R2lo, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R2lo_row16 : okD dR2lo ((q4R2lo.drop 16).take 1) ((data_q4R2lo.drop 16).take 1) = true := by
  rw [q4R2lo, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R2lo_row17 : okD dR2lo ((q4R2lo.drop 17).take 1) ((data_q4R2lo.drop 17).take 1) = true := by
  rw [q4R2lo, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R2lo_row18 : okD dR2lo ((q4R2lo.drop 18).take 1) ((data_q4R2lo.drop 18).take 1) = true := by
  rw [q4R2lo, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R2lo_row19 : okD dR2lo ((q4R2lo.drop 19).take 1) ((data_q4R2lo.drop 19).take 1) = true := by
  rw [q4R2lo, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R2lo_row20 : okD dR2lo ((q4R2lo.drop 20).take 1) ((data_q4R2lo.drop 20).take 1) = true := by
  rw [q4R2lo, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
/-- The rows 14–20 of `dR2lo · q4R2lo` are integers, those of `data_q4R2lo`. -/
theorem q4d_R2lo_part3 :
    okD dR2lo ((q4R2lo.drop 14).take 7) ((data_q4R2lo.drop 14).take 7) = true :=
  okD_take_next 14 6 15 rfl q4d_R2lo_row14 <|
    okD_take_next 15 5 16 rfl q4d_R2lo_row15 <|
    okD_take_next 16 4 17 rfl q4d_R2lo_row16 <|
    okD_take_next 17 3 18 rfl q4d_R2lo_row17 <|
    okD_take_next 18 2 19 rfl q4d_R2lo_row18 <|
    okD_take_next 19 1 20 rfl q4d_R2lo_row19 <|
    q4d_R2lo_row20

end D4Packing.Scalar
