/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.PolyL

/-!
# The polynomials of Lemma A.2

The coefficient vector `co` of `P_w = 𝓑_co` (Appendix A.2), `P_w` in monomial form, the polynomial
`P` of Lemma 2.1, and composition of polynomials, for the sign tests that prove Lemma A.2.
-/

namespace D4Packing.Scalar

/-- The coefficient vector `co` of Appendix A.2, so that `P_w = 𝓑_co`. -/
def coW : List ℤ := [1000000, 954024, 911474, 902793, 584468, 1520818, 723031, -6547590,
    31214065, -77538076,
  144779104, -206270905, 230724510, -205849328, 128801311, -59777808]

/-- `P_w` in monomial form, written out; its value is `𝓑_co` by `evq_pwLit`. -/
def pwLit : List ℚ := [1, -17241 / 25000, 35973 / 100000, 2770313 / 200000, -25522497 / 50000,
  1713052341 / 250000, -8751493751 / 200000, 289686969 / 2500,
      35932109499 / 200000, -486810965641 / 200000,
  8786697438519 / 1000000, -3573688334853 / 200000, 4509998710763 / 200000, -3508090522419 / 200000,
  308943070281 / 40000, -1475512560021 / 1000000]

/-- The composition `p(q(x))`. -/
def compP : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: l, q => addQ [a] (mulQ q (compP l q))

/-- The polynomial `P` of Lemma 2.1, so that `K₁(s) = max{0, P(s − 2)}` on `[2, 2.64]`. -/
def PQ : List ℚ := [1, -922107 / 250000, 664149 / 160000, -72161 / 51200,
    4985 / 8192, -609375 / 524288,
  3046875 / 4194304, -25390625 / 134217728]

end D4Packing.Scalar
