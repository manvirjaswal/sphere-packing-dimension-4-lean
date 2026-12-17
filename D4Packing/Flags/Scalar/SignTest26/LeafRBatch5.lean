/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest26.SignLogic
import D4Packing.Flags.Scalar.Data26

import D4Packing.Flags.Scalar.SignTest26.RightCoefficients

/-! # Bernstein coefficients on one subsquare for (2.6) -/

namespace D4Packing.Scalar.Q6LeafR

set_option maxHeartbeats 0 in
theorem rows_48 : (((toB radd [] (hxR (polyQ6Z))).drop 48).take 4).all bernsteinRowOK = true := by
  rw [q6RightCoefficients_eq]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows_52 : (((toB radd [] (hxR (polyQ6Z))).drop 52).take 4).all bernsteinRowOK = true := by
  rw [q6RightCoefficients_eq]
  decide +kernel

set_option maxHeartbeats 0 in
theorem rows_56 : (((toB radd [] (hxR (polyQ6Z))).drop 56).take 4).all bernsteinRowOK = true := by
  rw [q6RightCoefficients_eq]
  decide +kernel

end D4Packing.Scalar.Q6LeafR
