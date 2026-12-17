/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest26.Substitution8
import D4Packing.Flags.Scalar.SignTest26.SubstitutionData6

/-! # Substitution in rows `6` and later -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q6Substitution_eq_6 : homAux 41 6 (Gt.drop 6) = q6SubstitutionData6 := by
  rw [homAux_drop 41 6 2 8 Gt rfl (by rw [q6Gt_eq]; decide +kernel),
    q6Substitution_eq_8, q6Gt_eq]
  decide +kernel

end D4Packing.Scalar
