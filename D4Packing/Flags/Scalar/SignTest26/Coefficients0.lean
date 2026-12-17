/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest26.Chunks
import D4Packing.Flags.Scalar.SignTest26.UcData

/-! # Coefficients of `U_c` from `0` on -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q6Uc_eq_0 : Uc 0 = q6UcData0 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q6Uc_eq_1 : Uc 1 = q6UcData1 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q6Uc_eq_2 : Uc 2 = q6UcData2 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q6Uc_eq_3 : Uc 3 = q6UcData3 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q6Uc_eq_4 : Uc 4 = q6UcData4 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q6Uc_eq_5 : Uc 5 = q6UcData5 := by decide +kernel

end D4Packing.Scalar
