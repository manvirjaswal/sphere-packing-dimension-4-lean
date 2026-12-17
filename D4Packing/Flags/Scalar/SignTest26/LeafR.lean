/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest26.SignLogic
import D4Packing.Flags.Scalar.Data26

import D4Packing.Flags.Scalar.SignTest26.LeafRBatch1
import D4Packing.Flags.Scalar.SignTest26.LeafRBatch2
import D4Packing.Flags.Scalar.SignTest26.LeafRBatch3
import D4Packing.Flags.Scalar.SignTest26.LeafRBatch4
import D4Packing.Flags.Scalar.SignTest26.LeafRBatch5
import D4Packing.Flags.Scalar.SignTest26.LeafRBatch6
import D4Packing.Flags.Scalar.SignTest26.LeafRBatch7
import D4Packing.Flags.Scalar.SignTest26.LeafRBatch8

/-! # Bernstein coefficients on one subsquare for (2.6) -/

namespace D4Packing.Scalar

open Q6LeafR

theorem q6LeafR_ok : chk2 7 false (hxR (polyQ6Z)) = true := by
  apply chk2_of_bern2
  change (toB radd [] (hxR (polyQ6Z))).all bernsteinRowOK = true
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
