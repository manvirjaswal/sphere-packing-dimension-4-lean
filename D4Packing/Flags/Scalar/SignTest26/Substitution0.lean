/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest26.Substitution2
import D4Packing.Flags.Scalar.SignTest26.SubstitutionData0

/-! # Substitution in rows `0` and later -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q6Substitution_eq_0 : homAux 41 0 (Gt.drop 0) = q6SubstitutionData0 := by
  rw [homAux_drop 41 0 2 2 Gt rfl (by rw [q6Gt_eq]; decide +kernel),
    q6Substitution_eq_2, q6Gt_eq]
  decide +kernel

end D4Packing.Scalar
