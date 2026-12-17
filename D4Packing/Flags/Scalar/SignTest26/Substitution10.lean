/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest26.Substitution12
import D4Packing.Flags.Scalar.SignTest26.SubstitutionData10

/-! # Substitution in rows `10` and later -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q6Substitution_eq_10 : homAux 41 10 (Gt.drop 10) = q6SubstitutionData10 := by
  rw [homAux_drop 41 10 2 12 Gt rfl (by rw [q6Gt_eq]; decide +kernel),
    q6Substitution_eq_12, q6Gt_eq]
  decide +kernel

end D4Packing.Scalar
