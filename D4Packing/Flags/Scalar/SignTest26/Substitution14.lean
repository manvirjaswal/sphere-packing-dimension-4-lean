/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest26.Substitution16
import D4Packing.Flags.Scalar.SignTest26.SubstitutionData14

/-! # Substitution in rows `14` and later -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q6Substitution_eq_14 : homAux 41 14 (Gt.drop 14) = q6SubstitutionData14 := by
  rw [homAux_drop 41 14 2 16 Gt rfl (by rw [q6Gt_eq]; decide +kernel),
    q6Substitution_eq_16, q6Gt_eq]
  decide +kernel

end D4Packing.Scalar
