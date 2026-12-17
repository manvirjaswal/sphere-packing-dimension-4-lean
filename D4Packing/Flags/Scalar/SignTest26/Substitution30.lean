/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest26.Substitution36
import D4Packing.Flags.Scalar.SignTest26.SubstitutionData30

/-! # Substitution in rows `30` and later -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q6Substitution_eq_30 : homAux 41 30 (Gt.drop 30) = q6SubstitutionData30 := by
  rw [homAux_drop 41 30 6 36 Gt rfl (by rw [q6Gt_eq]; decide +kernel),
    q6Substitution_eq_36, q6Gt_eq]
  decide +kernel

end D4Packing.Scalar
