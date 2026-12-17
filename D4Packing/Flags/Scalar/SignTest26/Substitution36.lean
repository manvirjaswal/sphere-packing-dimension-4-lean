/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest26.Substitution42
import D4Packing.Flags.Scalar.SignTest26.SubstitutionData36

/-! # Substitution in rows `36` and later -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q6Substitution_eq_36 : homAux 41 36 (Gt.drop 36) = q6SubstitutionData36 := by
  rw [homAux_drop 41 36 6 42 Gt rfl (by rw [q6Gt_eq]; decide +kernel),
    q6Substitution_eq_42, q6Gt_eq]
  decide +kernel

end D4Packing.Scalar
