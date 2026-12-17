/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest26.Substitution22
import D4Packing.Flags.Scalar.SignTest26.SubstitutionData20

/-! # Substitution in rows `20` and later -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q6Substitution_eq_20 : homAux 41 20 (Gt.drop 20) = q6SubstitutionData20 := by
  rw [homAux_drop 41 20 2 22 Gt rfl (by rw [q6Gt_eq]; decide +kernel),
    q6Substitution_eq_22, q6Gt_eq]
  decide +kernel

end D4Packing.Scalar
