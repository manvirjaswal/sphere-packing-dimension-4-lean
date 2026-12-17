/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest26.Chunks
import D4Packing.Flags.Scalar.SignTest26.UcData

/-! # Coefficients of `U_c` from `6` on -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q6Uc_eq_6 : Uc 6 = q6UcData6 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q6Uc_eq_7 : Uc 7 = q6UcData7 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q6Uc_eq_8 : Uc 8 = q6UcData8 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q6Uc_eq_9 : Uc 9 = q6UcData9 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q6Uc_eq_10 : Uc 10 = q6UcData10 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q6Uc_eq_11 : Uc 11 = q6UcData11 := by decide +kernel

end D4Packing.Scalar
