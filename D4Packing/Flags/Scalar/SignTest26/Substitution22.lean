/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest26.Substitution24
import D4Packing.Flags.Scalar.SignTest26.SubstitutionData22

/-! # Substitution in rows `22` and later -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q6Substitution_eq_22 : homAux 41 22 (Gt.drop 22) = q6SubstitutionData22 := by
  rw [homAux_drop 41 22 2 24 Gt rfl (by rw [q6Gt_eq]; decide +kernel),
    q6Substitution_eq_24, q6Gt_eq]
  decide +kernel

end D4Packing.Scalar
