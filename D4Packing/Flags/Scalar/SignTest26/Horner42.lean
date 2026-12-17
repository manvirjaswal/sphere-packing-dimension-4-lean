/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest26.Coefficients42
import D4Packing.Flags.Scalar.SignTest26.HornerData42

/-! # Horner evaluation of `G2` from index `42` on -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q6Horner_eq_42 : hornRange 42 = q6HornerData42 := by
  rw [hornRange_split 42 1 43 rfl (by decide)]
  change hornPrefix gamP [] [liftY (Uc 42)] = q6HornerData42
  rw [q6Uc_eq_42]
  decide +kernel

end D4Packing.Scalar
