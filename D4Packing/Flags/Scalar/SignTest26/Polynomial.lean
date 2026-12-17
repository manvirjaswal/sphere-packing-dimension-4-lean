/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest26.Substitution0
import D4Packing.Flags.Scalar.Data26
import D4Packing.Flags.Scalar.SignTest26.ListSlices

/-! # The rational coefficients of `Q6` -/

namespace D4Packing.Scalar

/-- The common denominator of the coefficients of `Q6`. -/
def q6Denominator : ℕ := 16112469804322966788330228831301127477525234879585013770224455952464268641264938197715555323104223378051772784128007719485554586288128000000

/-- The rational coefficients represented by the packed integer data. -/
def q6Coefficients : P2 := polyQ6Z.map (List.map (mkRat · q6Denominator))

/-- `Q6`, using the rational coefficients of `HomG` directly. -/
def q6Polynomial : P2 :=
  add2 (add2 (smul2 (-1 / 2) (mul2 (liftX [1, -1 / 2]) (mul2 K7 (mul2 NWp q6SubstitutionData0)))) T2p)
    (add2 T3p T4p)

private theorem q6HomG_eq : HomG = q6SubstitutionData0 := by
  simpa only [HomG, List.drop_zero] using q6Substitution_eq_0

theorem q6Polynomial_eq : Q6 = q6Polynomial := by
  rw [Q6, T1p, q6HomG_eq, q6Polynomial]

end D4Packing.Scalar
