/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest26.Coefficients18
import D4Packing.Flags.Scalar.SignTest26.HornerData18
import D4Packing.Flags.Scalar.SignTest26.Horner24

/-! # Horner evaluation of `G2` from index `18` on -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q6Horner_eq_18 : hornRange 18 = q6HornerData18 := by
  rw [hornRange_split 18 6 24 rfl (by decide), q6Horner_eq_24]
  change hornPrefix gamP q6HornerData24 [liftY (Uc 18), liftY (Uc 19), liftY (Uc 20), liftY (Uc 21), liftY (Uc 22), liftY (Uc 23)] = q6HornerData18
  rw [q6Uc_eq_18, q6Uc_eq_19, q6Uc_eq_20, q6Uc_eq_21, q6Uc_eq_22, q6Uc_eq_23]
  decide +kernel

end D4Packing.Scalar
