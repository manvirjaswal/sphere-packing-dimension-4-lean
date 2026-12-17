/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest26.Chunks
import D4Packing.Flags.Scalar.SignTest26.UcData

/-! # Coefficients of `U_c` from `12` on -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q6Uc_eq_12 : Uc 12 = q6UcData12 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q6Uc_eq_13 : Uc 13 = q6UcData13 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q6Uc_eq_14 : Uc 14 = q6UcData14 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q6Uc_eq_15 : Uc 15 = q6UcData15 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q6Uc_eq_16 : Uc 16 = q6UcData16 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q6Uc_eq_17 : Uc 17 = q6UcData17 := by decide +kernel

end D4Packing.Scalar
