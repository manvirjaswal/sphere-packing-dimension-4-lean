/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest26.Coefficients24
import D4Packing.Flags.Scalar.SignTest26.HornerData24
import D4Packing.Flags.Scalar.SignTest26.Horner30

/-! # Horner evaluation of `G2` from index `24` on -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q6Horner_eq_24 : hornRange 24 = q6HornerData24 := by
  rw [hornRange_split 24 6 30 rfl (by decide), q6Horner_eq_30]
  change hornPrefix gamP q6HornerData30 [liftY (Uc 24), liftY (Uc 25), liftY (Uc 26), liftY (Uc 27), liftY (Uc 28), liftY (Uc 29)] = q6HornerData24
  rw [q6Uc_eq_24, q6Uc_eq_25, q6Uc_eq_26, q6Uc_eq_27, q6Uc_eq_28, q6Uc_eq_29]
  decide +kernel

end D4Packing.Scalar
