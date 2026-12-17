/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest26.Substitution10
import D4Packing.Flags.Scalar.SignTest26.SubstitutionData8

/-! # Substitution in rows `8` and later -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q6Substitution_eq_8 : homAux 41 8 (Gt.drop 8) = q6SubstitutionData8 := by
  rw [homAux_drop 41 8 2 10 Gt rfl (by rw [q6Gt_eq]; decide +kernel),
    q6Substitution_eq_10, q6Gt_eq]
  decide +kernel

end D4Packing.Scalar
