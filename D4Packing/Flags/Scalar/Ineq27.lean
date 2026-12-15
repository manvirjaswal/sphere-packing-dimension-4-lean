/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest27
import D4Packing.Flags.Scalar.F0001Nonneg

/-!
# The inequality (2.7)

(2.7) for the `F` of (2.1): the sign test of the polynomial of (2.7) (`ineq27_of_F1nonneg`) together
with `F(0, 0, 0, 1) ≥ 0` (`F0001_nonneg`).
-/

namespace D4Packing.Scalar

/-- **(2.7)** For `0 ≤ a ≤ b ≤ c ≤ d ≤ 1` with `a < 1`, `F(0, 0, 0, d) + d H(d) p₅(d) ≥ 0`. -/
theorem ineq27 : ∀ a b c d, D4Packing.CellBounds.Region a b c d →
    0 ≤ D4Packing.CellBounds.Fabcd 0 0 0 d +
      d * D4Packing.CellBounds.Hfun d * D4Packing.CellBounds.pm 5 d :=
  ineq27_of_F1nonneg F0001_nonneg

end D4Packing.Scalar
