/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest26.Substitution30
import D4Packing.Flags.Scalar.SignTest26.SubstitutionData24

/-! # Substitution in rows `24` and later -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q6Substitution_eq_24 : homAux 41 24 (Gt.drop 24) = q6SubstitutionData24 := by
  rw [homAux_drop 41 24 6 30 Gt rfl (by rw [q6Gt_eq]; decide +kernel),
    q6Substitution_eq_30, q6Gt_eq]
  decide +kernel

end D4Packing.Scalar
