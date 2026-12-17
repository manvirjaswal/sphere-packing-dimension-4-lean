/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest26.Coefficients36
import D4Packing.Flags.Scalar.SignTest26.HornerData36
import D4Packing.Flags.Scalar.SignTest26.Horner42

/-! # Horner evaluation of `G2` from index `36` on -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q6Horner_eq_36 : hornRange 36 = q6HornerData36 := by
  rw [hornRange_split 36 6 42 rfl (by decide), q6Horner_eq_42]
  change hornPrefix gamP q6HornerData42 [liftY (Uc 36), liftY (Uc 37), liftY (Uc 38), liftY (Uc 39), liftY (Uc 40), liftY (Uc 41)] = q6HornerData36
  rw [q6Uc_eq_36, q6Uc_eq_37, q6Uc_eq_38, q6Uc_eq_39, q6Uc_eq_40, q6Uc_eq_41]
  decide +kernel

end D4Packing.Scalar
