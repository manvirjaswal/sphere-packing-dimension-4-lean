/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest26.Substitution6
import D4Packing.Flags.Scalar.SignTest26.SubstitutionData4

/-! # Substitution in rows `4` and later -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q6Substitution_eq_4 : homAux 41 4 (Gt.drop 4) = q6SubstitutionData4 := by
  rw [homAux_drop 41 4 2 6 Gt rfl (by rw [q6Gt_eq]; decide +kernel),
    q6Substitution_eq_6, q6Gt_eq]
  decide +kernel

end D4Packing.Scalar
