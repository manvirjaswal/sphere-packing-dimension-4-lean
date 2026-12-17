/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest26.Coefficients0
import D4Packing.Flags.Scalar.SignTest26.HornerData0
import D4Packing.Flags.Scalar.SignTest26.Horner6

/-! # Horner evaluation of `G2` from index `0` on -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q6Horner_eq_0 : hornRange 0 = q6HornerData0 := by
  rw [hornRange_split 0 6 6 rfl (by decide), q6Horner_eq_6]
  change hornPrefix gamP q6HornerData6 [liftY (Uc 0), liftY (Uc 1), liftY (Uc 2), liftY (Uc 3), liftY (Uc 4), liftY (Uc 5)] = q6HornerData0
  rw [q6Uc_eq_0, q6Uc_eq_1, q6Uc_eq_2, q6Uc_eq_3, q6Uc_eq_4, q6Uc_eq_5]
  decide +kernel

end D4Packing.Scalar
