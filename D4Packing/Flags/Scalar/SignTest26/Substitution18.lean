/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest26.Substitution20
import D4Packing.Flags.Scalar.SignTest26.SubstitutionData18

/-! # Substitution in rows `18` and later -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q6Substitution_eq_18 : homAux 41 18 (Gt.drop 18) = q6SubstitutionData18 := by
  rw [homAux_drop 41 18 2 20 Gt rfl (by rw [q6Gt_eq]; decide +kernel),
    q6Substitution_eq_20, q6Gt_eq]
  decide +kernel

end D4Packing.Scalar
