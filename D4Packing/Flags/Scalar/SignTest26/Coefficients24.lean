/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest26.Chunks
import D4Packing.Flags.Scalar.SignTest26.UcData

/-! # Coefficients of `U_c` from `24` on -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q6Uc_eq_24 : Uc 24 = q6UcData24 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q6Uc_eq_25 : Uc 25 = q6UcData25 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q6Uc_eq_26 : Uc 26 = q6UcData26 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q6Uc_eq_27 : Uc 27 = q6UcData27 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q6Uc_eq_28 : Uc 28 = q6UcData28 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q6Uc_eq_29 : Uc 29 = q6UcData29 := by decide +kernel

end D4Packing.Scalar
