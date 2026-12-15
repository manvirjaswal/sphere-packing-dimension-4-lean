/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq26FromSignTest
import D4Packing.Flags.Scalar.SignTest26

/-!
# The inequality (2.6)

(2.6) for the `F` of (2.1), for `c > 0`: the bound of Appendix A.4 (`ineq26_of`), with the vanishing
of the top rows of `Gt` (`gtRest`) and the sign test of the polynomial of (2.6) (`q6pos`).
-/

namespace D4Packing.Scalar

/-- **(2.6)** For `0 ≤ a ≤ b ≤ c ≤ d ≤ 1` with `a < 1`,
`(F(0, 0, c, d) − F(0, 0, 0, d))/c + C(c) p₄(c) ≥ H(d)/(1 + d − c)` (for `c > 0`). -/
theorem ineq26 : ∀ a b c d, D4Packing.CellBounds.Region a b c d → 0 < c →
    D4Packing.CellBounds.Hfun d / (1 + d - c) ≤ (D4Packing.CellBounds.Fabcd 0 0 c d -
        D4Packing.CellBounds.Fabcd 0 0 0
        d) / c + D4Packing.CellBounds.Cfun c * D4Packing.CellBounds.pm 4 c :=
  ineq26_of gtRest q6pos

end D4Packing.Scalar
