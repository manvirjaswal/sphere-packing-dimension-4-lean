/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest26.Horner0

/-! # The retained rows of `GtFull` -/

namespace D4Packing.Scalar

/-- The rows of the quotient that enter the polynomial substitution. -/
def q6GtData : P2 := (tailY q6HornerData0).take 42

theorem q6Gt_eq : Gt = q6GtData := by
  simp only [Gt, GtFull, G2_eq_hornRange, q6Horner_eq_0, q6GtData]

end D4Packing.Scalar
