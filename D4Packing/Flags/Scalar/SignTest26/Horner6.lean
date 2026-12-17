/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest26.Coefficients6
import D4Packing.Flags.Scalar.SignTest26.HornerData6
import D4Packing.Flags.Scalar.SignTest26.Horner12

/-! # Horner evaluation of `G2` from index `6` on -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q6Horner_eq_6 : hornRange 6 = q6HornerData6 := by
  rw [hornRange_split 6 6 12 rfl (by decide), q6Horner_eq_12]
  change hornPrefix gamP q6HornerData12 [liftY (Uc 6), liftY (Uc 7), liftY (Uc 8), liftY (Uc 9), liftY (Uc 10), liftY (Uc 11)] = q6HornerData6
  rw [q6Uc_eq_6, q6Uc_eq_7, q6Uc_eq_8, q6Uc_eq_9, q6Uc_eq_10, q6Uc_eq_11]
  decide +kernel

end D4Packing.Scalar
