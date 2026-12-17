/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest26.Coefficients30
import D4Packing.Flags.Scalar.SignTest26.HornerData30
import D4Packing.Flags.Scalar.SignTest26.Horner36

/-! # Horner evaluation of `G2` from index `30` on -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q6Horner_eq_30 : hornRange 30 = q6HornerData30 := by
  rw [hornRange_split 30 6 36 rfl (by decide), q6Horner_eq_36]
  change hornPrefix gamP q6HornerData36 [liftY (Uc 30), liftY (Uc 31), liftY (Uc 32), liftY (Uc 33), liftY (Uc 34), liftY (Uc 35)] = q6HornerData30
  rw [q6Uc_eq_30, q6Uc_eq_31, q6Uc_eq_32, q6Uc_eq_33, q6Uc_eq_34, q6Uc_eq_35]
  decide +kernel

end D4Packing.Scalar
