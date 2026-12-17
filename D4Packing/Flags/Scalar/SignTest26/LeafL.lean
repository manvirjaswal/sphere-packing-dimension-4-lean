/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest26.SignLogic
import D4Packing.Flags.Scalar.Data26

/-! # Bernstein coefficients on one subsquare for (2.6) -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
private theorem rows_0 : (((toB radd [] (hxL (polyQ6Z))).drop 0).take 4).all bernsteinRowOK = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem rows_4 : (((toB radd [] (hxL (polyQ6Z))).drop 4).take 4).all bernsteinRowOK = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem rows_8 : (((toB radd [] (hxL (polyQ6Z))).drop 8).take 4).all bernsteinRowOK = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem rows_12 : (((toB radd [] (hxL (polyQ6Z))).drop 12).take 4).all bernsteinRowOK = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem rows_16 : (((toB radd [] (hxL (polyQ6Z))).drop 16).take 4).all bernsteinRowOK = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem rows_20 : (((toB radd [] (hxL (polyQ6Z))).drop 20).take 4).all bernsteinRowOK = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem rows_24 : (((toB radd [] (hxL (polyQ6Z))).drop 24).take 4).all bernsteinRowOK = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem rows_28 : (((toB radd [] (hxL (polyQ6Z))).drop 28).take 4).all bernsteinRowOK = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem rows_32 : (((toB radd [] (hxL (polyQ6Z))).drop 32).take 4).all bernsteinRowOK = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem rows_36 : (((toB radd [] (hxL (polyQ6Z))).drop 36).take 4).all bernsteinRowOK = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem rows_40 : (((toB radd [] (hxL (polyQ6Z))).drop 40).take 4).all bernsteinRowOK = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem rows_44 : (((toB radd [] (hxL (polyQ6Z))).drop 44).take 4).all bernsteinRowOK = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem rows_48 : (((toB radd [] (hxL (polyQ6Z))).drop 48).take 4).all bernsteinRowOK = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem rows_52 : (((toB radd [] (hxL (polyQ6Z))).drop 52).take 4).all bernsteinRowOK = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem rows_56 : (((toB radd [] (hxL (polyQ6Z))).drop 56).take 4).all bernsteinRowOK = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem rows_60 : (((toB radd [] (hxL (polyQ6Z))).drop 60).take 4).all bernsteinRowOK = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem rows_64 : (((toB radd [] (hxL (polyQ6Z))).drop 64).take 4).all bernsteinRowOK = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem rows_68 : (((toB radd [] (hxL (polyQ6Z))).drop 68).take 4).all bernsteinRowOK = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem rows_72 : (((toB radd [] (hxL (polyQ6Z))).drop 72).take 4).all bernsteinRowOK = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem rows_76 : (((toB radd [] (hxL (polyQ6Z))).drop 76).take 4).all bernsteinRowOK = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem rows_80 : (((toB radd [] (hxL (polyQ6Z))).drop 80).take 4).all bernsteinRowOK = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem rows_84 : (((toB radd [] (hxL (polyQ6Z))).drop 84).take 4).all bernsteinRowOK = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem rows_88 : (((toB radd [] (hxL (polyQ6Z))).drop 88).take 4).all bernsteinRowOK = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem rows_92 : ((toB radd [] (hxL (polyQ6Z))).drop 92).all bernsteinRowOK = true := by
  decide +kernel

theorem q6LeafL_ok : chk2 7 false (hxL (polyQ6Z)) = true := by
  apply chk2_of_bern2
  change (toB radd [] (hxL (polyQ6Z))).all bernsteinRowOK = true
  simpa only [List.drop_zero] using
      bernsteinRows_drop 0 4 4 rfl rows_0 <|
      bernsteinRows_drop 4 4 8 rfl rows_4 <|
      bernsteinRows_drop 8 4 12 rfl rows_8 <|
      bernsteinRows_drop 12 4 16 rfl rows_12 <|
      bernsteinRows_drop 16 4 20 rfl rows_16 <|
      bernsteinRows_drop 20 4 24 rfl rows_20 <|
      bernsteinRows_drop 24 4 28 rfl rows_24 <|
      bernsteinRows_drop 28 4 32 rfl rows_28 <|
      bernsteinRows_drop 32 4 36 rfl rows_32 <|
      bernsteinRows_drop 36 4 40 rfl rows_36 <|
      bernsteinRows_drop 40 4 44 rfl rows_40 <|
      bernsteinRows_drop 44 4 48 rfl rows_44 <|
      bernsteinRows_drop 48 4 52 rfl rows_48 <|
      bernsteinRows_drop 52 4 56 rfl rows_52 <|
      bernsteinRows_drop 56 4 60 rfl rows_56 <|
      bernsteinRows_drop 60 4 64 rfl rows_60 <|
      bernsteinRows_drop 64 4 68 rfl rows_64 <|
      bernsteinRows_drop 68 4 72 rfl rows_68 <|
      bernsteinRows_drop 72 4 76 rfl rows_72 <|
      bernsteinRows_drop 76 4 80 rfl rows_76 <|
      bernsteinRows_drop 80 4 84 rfl rows_80 <|
      bernsteinRows_drop 84 4 88 rfl rows_84 <|
      bernsteinRows_drop 88 4 92 rfl rows_88 <|
      rows_92

end D4Packing.Scalar
