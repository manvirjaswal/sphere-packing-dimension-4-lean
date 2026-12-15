/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Bern2

/-!
# Integer data packed into one natural number

The integer coefficients of the sign tests of Appendix A.5 are stored as one natural number each, a
single literal that elaborates fast. An entry `c` is stored as `c + 2^(W−1)` in `W` bits, the first
entry in the lowest bits. The decoded lists are only inputs of the sign tests, whose soundness does
not depend on where their input comes from.
-/

namespace D4Packing.Scalar

/-- The list of `k` entries of width `W` read from `N`, lowest bits first. -/
def unpackList (W : ℕ) : ℕ → ℕ → List ℤ
  | 0, _ => []
  | k + 1, N => ((N &&& (2 ^ W - 1) : ℕ) - (2 ^ (W - 1) : ℕ) : ℤ) :: unpackList W k (N >>> W)

end D4Packing.Scalar
