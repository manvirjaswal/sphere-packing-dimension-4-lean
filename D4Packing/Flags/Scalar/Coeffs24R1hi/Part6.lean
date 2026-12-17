/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Coeffs24Slices
import D4Packing.Flags.Scalar.Data24

import D4Packing.Flags.Scalar.Coeffs24G2.Rows

/-!
# The data of `q4R1hi`, rows 35–42

`dR1hi · q4R1hi` has integer coefficients in the rows 35–42, and they are those of `data_q4R1hi`; by
kernel reduction.
-/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
private theorem q4d_R1hi_row35 : okD dR1hi ((q4R1hi.drop 35).take 1) ((data_q4R1hi.drop 35).take 1) = true := by
  rw [q4R1hi, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R1hi_row36 : okD dR1hi ((q4R1hi.drop 36).take 1) ((data_q4R1hi.drop 36).take 1) = true := by
  rw [q4R1hi, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R1hi_row37 : okD dR1hi ((q4R1hi.drop 37).take 1) ((data_q4R1hi.drop 37).take 1) = true := by
  rw [q4R1hi, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R1hi_row38 : okD dR1hi ((q4R1hi.drop 38).take 1) ((data_q4R1hi.drop 38).take 1) = true := by
  rw [q4R1hi, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R1hi_row39 : okD dR1hi ((q4R1hi.drop 39).take 1) ((data_q4R1hi.drop 39).take 1) = true := by
  rw [q4R1hi, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R1hi_row40 : okD dR1hi ((q4R1hi.drop 40).take 1) ((data_q4R1hi.drop 40).take 1) = true := by
  rw [q4R1hi, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R1hi_row41 : okD dR1hi ((q4R1hi.drop 41).take 1) ((data_q4R1hi.drop 41).take 1) = true := by
  rw [q4R1hi, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem q4d_R1hi_row42 : okD dR1hi (q4R1hi.drop 42) (data_q4R1hi.drop 42) = true := by
  rw [q4R1hi, q4Gk, q4G2, q4G2Coeffs_eq]
  decide +kernel

set_option maxHeartbeats 0 in
/-- The rows 35–42 of `dR1hi · q4R1hi` are integers, those of `data_q4R1hi`. -/
theorem q4d_R1hi_part6 :
    okD dR1hi (q4R1hi.drop 35) (data_q4R1hi.drop 35) = true :=
  okD_drop 35 1 36 rfl q4d_R1hi_row35 <|
    okD_drop 36 1 37 rfl q4d_R1hi_row36 <|
    okD_drop 37 1 38 rfl q4d_R1hi_row37 <|
    okD_drop 38 1 39 rfl q4d_R1hi_row38 <|
    okD_drop 39 1 40 rfl q4d_R1hi_row39 <|
    okD_drop 40 1 41 rfl q4d_R1hi_row40 <|
    okD_drop 41 1 42 rfl q4d_R1hi_row41 <|
    q4d_R1hi_row42

end D4Packing.Scalar
