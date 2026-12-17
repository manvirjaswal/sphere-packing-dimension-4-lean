/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest26.Chunks
import D4Packing.Flags.Scalar.SignTest26.UcData

/-! # Coefficients of `U_c` from `30` on -/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
theorem q6Uc_eq_30 : Uc 30 = q6UcData30 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q6Uc_eq_31 : Uc 31 = q6UcData31 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q6Uc_eq_32 : Uc 32 = q6UcData32 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q6Uc_eq_33 : Uc 33 = q6UcData33 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q6Uc_eq_34 : Uc 34 = q6UcData34 := by decide +kernel

set_option maxHeartbeats 0 in
theorem q6Uc_eq_35 : Uc 35 = q6UcData35 := by decide +kernel

end D4Packing.Scalar
