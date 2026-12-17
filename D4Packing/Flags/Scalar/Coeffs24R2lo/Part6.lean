/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Coeffs24Slices
import D4Packing.Flags.Scalar.Data24

import D4Packing.Flags.Scalar.Coeffs24G2.Rows

/-!
# The data of `q4R2lo`, rows 35–42

`dR2lo · q4R2lo` has integer coefficients in the rows 35–42, and they are those of `data_q4R2lo`; by
kernel reduction.
-/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
private theorem q4d_R2lo_row35 : okD dR2lo ((q4R2lo.drop 35).take 1) ((data_q4R2lo.drop 35).take 1) = true := by
  rw [q4R2lo, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R2lo_row36 : okD dR2lo ((q4R2lo.drop 36).take 1) ((data_q4R2lo.drop 36).take 1) = true := by
  rw [q4R2lo, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R2lo_row37 : okD dR2lo ((q4R2lo.drop 37).take 1) ((data_q4R2lo.drop 37).take 1) = true := by
  rw [q4R2lo, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R2lo_row38 : okD dR2lo ((q4R2lo.drop 38).take 1) ((data_q4R2lo.drop 38).take 1) = true := by
  rw [q4R2lo, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R2lo_row39 : okD dR2lo ((q4R2lo.drop 39).take 1) ((data_q4R2lo.drop 39).take 1) = true := by
  rw [q4R2lo, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R2lo_row40 : okD dR2lo ((q4R2lo.drop 40).take 1) ((data_q4R2lo.drop 40).take 1) = true := by
  rw [q4R2lo, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R2lo_row41 : okD dR2lo ((q4R2lo.drop 41).take 1) ((data_q4R2lo.drop 41).take 1) = true := by
  rw [q4R2lo, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R2lo_row42 : okD dR2lo (q4R2lo.drop 42) (data_q4R2lo.drop 42) = true := by
  rw [q4R2lo, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
/-- The rows 35–42 of `dR2lo · q4R2lo` are integers, those of `data_q4R2lo`. -/
theorem q4d_R2lo_part6 :
    okD dR2lo (q4R2lo.drop 35) (data_q4R2lo.drop 35) = true :=
  okD_drop 35 1 36 rfl q4d_R2lo_row35 <|
    okD_drop 36 1 37 rfl q4d_R2lo_row36 <|
    okD_drop 37 1 38 rfl q4d_R2lo_row37 <|
    okD_drop 38 1 39 rfl q4d_R2lo_row38 <|
    okD_drop 39 1 40 rfl q4d_R2lo_row39 <|
    okD_drop 40 1 41 rfl q4d_R2lo_row40 <|
    okD_drop 41 1 42 rfl q4d_R2lo_row41 <|
    q4d_R2lo_row42

end D4Packing.Scalar
