/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest26.Substitution18
import D4Packing.Flags.Scalar.SignTest26.SubstitutionData16

/-! # Substitution in rows `16` and later -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q6Substitution_eq_16 : homAux 41 16 (Gt.drop 16) = q6SubstitutionData16 := by
  rw [homAux_drop 41 16 2 18 Gt rfl (by rw [q6Gt_eq]; decide +kernel),
    q6Substitution_eq_18, q6Gt_eq]
  decide +kernel

end D4Packing.Scalar
