/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq27FromF0001

import D4Packing.Flags.Scalar.SignTest27.Polynomial

/-!
# The sign test of the polynomial of (2.7)

The polynomial `Q7` of (2.7) passes the sign test of Appendix A.5 on `[0, 1]`, decided by kernel
reduction; with `F(0,0,0,1) ≥ 0` this gives (2.7) for the `F` of (2.1).
-/
namespace D4Packing.Scalar

/-- The sign test of Appendix A.5 on `Q7`, with up to one halving. -/
theorem q7chk : chkQ 1 Q7 = true := by
  rw [q7Coefficients_eq]
  decide +kernel

/-- **(2.7)**: `F(0,0,0,d) + d H(d) p₅(d) ≥ 0`. (Given `F(0,0,0,1) ≥ 0`.) -/
theorem ineq27_of_F1nonneg (hF1 : F1nonneg) :
    ∀ a b c d, D4Packing.CellBounds.Region a b c d →
      0 ≤ D4Packing.CellBounds.Fabcd 0 0 0 d +
        d * D4Packing.CellBounds.Hfun d * D4Packing.CellBounds.pm 5 d :=
  ineq27_of hF1 (chkQ_sound 1 Q7 q7chk)

end D4Packing.Scalar
