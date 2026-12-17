/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Coeffs24Slices
import D4Packing.Flags.Scalar.Data24

import D4Packing.Flags.Scalar.Coeffs24G2.Rows

/-!
# The data of `q4R1lo`, rows 28–34

`dR1lo · q4R1lo` has integer coefficients in the rows 28–34, and they are those of `data_q4R1lo`; by
kernel reduction.
-/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
private theorem q4d_R1lo_row28 : okD dR1lo ((q4R1lo.drop 28).take 1) ((data_q4R1lo.drop 28).take 1) = true := by
  rw [q4R1lo, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R1lo_row29 : okD dR1lo ((q4R1lo.drop 29).take 1) ((data_q4R1lo.drop 29).take 1) = true := by
  rw [q4R1lo, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R1lo_row30 : okD dR1lo ((q4R1lo.drop 30).take 1) ((data_q4R1lo.drop 30).take 1) = true := by
  rw [q4R1lo, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R1lo_row31 : okD dR1lo ((q4R1lo.drop 31).take 1) ((data_q4R1lo.drop 31).take 1) = true := by
  rw [q4R1lo, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R1lo_row32 : okD dR1lo ((q4R1lo.drop 32).take 1) ((data_q4R1lo.drop 32).take 1) = true := by
  rw [q4R1lo, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R1lo_row33 : okD dR1lo ((q4R1lo.drop 33).take 1) ((data_q4R1lo.drop 33).take 1) = true := by
  rw [q4R1lo, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R1lo_row34 : okD dR1lo ((q4R1lo.drop 34).take 1) ((data_q4R1lo.drop 34).take 1) = true := by
  rw [q4R1lo, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
/-- The rows 28–34 of `dR1lo · q4R1lo` are integers, those of `data_q4R1lo`. -/
theorem q4d_R1lo_part5 :
    okD dR1lo ((q4R1lo.drop 28).take 7) ((data_q4R1lo.drop 28).take 7) = true :=
  okD_take_next 28 6 29 rfl q4d_R1lo_row28 <|
    okD_take_next 29 5 30 rfl q4d_R1lo_row29 <|
    okD_take_next 30 4 31 rfl q4d_R1lo_row30 <|
    okD_take_next 31 3 32 rfl q4d_R1lo_row31 <|
    okD_take_next 32 2 33 rfl q4d_R1lo_row32 <|
    okD_take_next 33 1 34 rfl q4d_R1lo_row33 <|
    q4d_R1lo_row34

end D4Packing.Scalar
