/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest26.Substitution14
import D4Packing.Flags.Scalar.SignTest26.SubstitutionData12

/-! # Substitution in rows `12` and later -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q6Substitution_eq_12 : homAux 41 12 (Gt.drop 12) = q6SubstitutionData12 := by
  rw [homAux_drop 41 12 2 14 Gt rfl (by rw [q6Gt_eq]; decide +kernel),
    q6Substitution_eq_14, q6Gt_eq]
  decide +kernel

end D4Packing.Scalar
