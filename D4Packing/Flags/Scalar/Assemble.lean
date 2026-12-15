/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq24
import D4Packing.Flags.Scalar.Ineq26
import D4Packing.Flags.Scalar.Ineq27

/-!
# (2.4)–(2.7) from (2.5)

The inequalities (2.4) for `a > 0` (`ineq24`), (2.6) for `c > 0` (`ineq26`) and (2.7)
(`ineq27`) are proved, so the four inequalities of Proposition 2.8 follow from (2.5) alone.
-/

namespace D4Packing.Scalar

open D4Packing.CellBounds D4Packing.PackingBounds

/-- **(2.5)** For `0 ≤ a ≤ b ≤ c ≤ d ≤ 1` with `a < 1`,
`p₃(b)(1+b−a)R + (F(0, b, c, d) − F(0, 0, c, d))/b ≥ C(b)` (for `a, b > 0`). -/
def Ineq25 : Prop := ∀ a b c d, Region a b c d → 0 < a → 0 < b →
    Cfun b ≤ pm 3 b * (1 + b - a) * ((Fabcd a b c d - Fabcd 0 b c d) / a) + (Fabcd 0 b c d - Fabcd 0
        0 c d) / b

/-- **(2.4)–(2.7)**: the statement `Ineqs24to27` holds, given `Ineq25`. -/
theorem ineqs24to27_of_ineq25 (h5 : Ineq25) : Ineqs24to27 := ⟨ineq24, h5, ineq26, ineq27⟩

end D4Packing.Scalar
