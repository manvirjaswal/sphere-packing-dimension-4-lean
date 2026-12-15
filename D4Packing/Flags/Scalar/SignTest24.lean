/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Data24

/-!
# The sign tests of the polynomials of (2.4)

The sign tests of Appendix A.5 of the five polynomials of (2.4) on their integer data: the Bernstein
coefficients on the unit square are nonnegative, with no subdivision. That the data equal the
polynomials computed from the definitions is checked separately, one polynomial per file.
-/

namespace D4Packing.Scalar

set_option maxHeartbeats 0 in
/-- The sign test of `q4R1lo` on its integer data. -/
theorem q4z_R1lo : chk2 0 true data_q4R1lo = true := by decide +kernel
set_option maxHeartbeats 0 in
/-- The sign test of `q4R1hi` on its integer data. -/
theorem q4z_R1hi : chk2 0 true data_q4R1hi = true := by decide +kernel
set_option maxHeartbeats 0 in
/-- The sign test of `q4R2lo` on its integer data. -/
theorem q4z_R2lo : chk2 0 true data_q4R2lo = true := by decide +kernel
set_option maxHeartbeats 0 in
/-- The sign test of `q4R2hi` on its integer data. -/
theorem q4z_R2hi : chk2 0 true data_q4R2hi = true := by decide +kernel
set_option maxHeartbeats 0 in
/-- The sign test of `q4G2` on its integer data. -/
theorem q4z_G2 : chk2 0 true data_q4G2 = true := by decide +kernel

end D4Packing.Scalar
