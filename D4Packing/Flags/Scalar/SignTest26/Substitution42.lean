/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest26.Trim
import D4Packing.Flags.Scalar.SignTest26.SubstitutionData42

/-! # Substitution in rows `42` and later -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q6Substitution_eq_42 : homAux 41 42 (Gt.drop 42) = q6SubstitutionData42 := by
  rw [q6Gt_eq]
  decide +kernel

end D4Packing.Scalar
