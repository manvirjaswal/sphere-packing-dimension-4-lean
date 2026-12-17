/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest26.Chunks
import D4Packing.Flags.Scalar.SignTest26.UcData

/-! # Coefficients of `U_c` from `18` on -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q6Uc_eq_18 : Uc 18 = q6UcData18 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q6Uc_eq_19 : Uc 19 = q6UcData19 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q6Uc_eq_20 : Uc 20 = q6UcData20 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q6Uc_eq_21 : Uc 21 = q6UcData21 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q6Uc_eq_22 : Uc 22 = q6UcData22 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q6Uc_eq_23 : Uc 23 = q6UcData23 := by decide +kernel

end D4Packing.Scalar
