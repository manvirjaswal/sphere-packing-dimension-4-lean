/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest26.Coefficients12
import D4Packing.Flags.Scalar.SignTest26.HornerData12
import D4Packing.Flags.Scalar.SignTest26.Horner18

/-! # Horner evaluation of `G2` from index `12` on -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q6Horner_eq_12 : hornRange 12 = q6HornerData12 := by
  rw [hornRange_split 12 6 18 rfl (by decide), q6Horner_eq_18]
  change hornPrefix gamP q6HornerData18 [liftY (Uc 12), liftY (Uc 13), liftY (Uc 14), liftY (Uc 15), liftY (Uc 16), liftY (Uc 17)] = q6HornerData12
  rw [q6Uc_eq_12, q6Uc_eq_13, q6Uc_eq_14, q6Uc_eq_15, q6Uc_eq_16, q6Uc_eq_17]
  decide +kernel

end D4Packing.Scalar
