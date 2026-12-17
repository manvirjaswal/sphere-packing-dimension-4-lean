/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Data24
import D4Packing.Flags.Scalar.SignTest24.Rows

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
private theorem rows_0 : (((toB radd [] data_q4R1hi).drop 0).take 6).all bernsteinRowOK = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem rows_6 : (((toB radd [] data_q4R1hi).drop 6).take 6).all bernsteinRowOK = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem rows_12 : (((toB radd [] data_q4R1hi).drop 12).take 6).all bernsteinRowOK = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem rows_18 : (((toB radd [] data_q4R1hi).drop 18).take 6).all bernsteinRowOK = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem rows_24 : (((toB radd [] data_q4R1hi).drop 24).take 6).all bernsteinRowOK = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem rows_30 : (((toB radd [] data_q4R1hi).drop 30).take 6).all bernsteinRowOK = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem rows_36 : (((toB radd [] data_q4R1hi).drop 36).take 6).all bernsteinRowOK = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem rows_42 : ((toB radd [] data_q4R1hi).drop 42).all bernsteinRowOK = true := by
  decide +kernel

/-- The sign test of `q4R1hi` on its integer data. -/
theorem q4z_R1hi : chk2 0 true data_q4R1hi = true := by
  change (toB radd [] data_q4R1hi).all bernsteinRowOK = true
  simpa only [List.drop_zero] using
    bernsteinRows_drop 0 6 6 rfl rows_0 <|
    bernsteinRows_drop 6 6 12 rfl rows_6 <|
    bernsteinRows_drop 12 6 18 rfl rows_12 <|
    bernsteinRows_drop 18 6 24 rfl rows_18 <|
    bernsteinRows_drop 24 6 30 rfl rows_24 <|
    bernsteinRows_drop 30 6 36 rfl rows_30 <|
    bernsteinRows_drop 36 6 42 rfl rows_36 <|
    rows_42

end D4Packing.Scalar
