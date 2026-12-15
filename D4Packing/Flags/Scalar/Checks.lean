/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.IntegralTestChecks

/-!
# The finite check for (2.5)

`Ineq25Check` states that the integral test of Appendix A.5, with order `ν = 42` and all its
consistency checks, passes on the second integrand of Appendix A.3; it is a closed Boolean
computation.
-/

namespace D4Packing.Scalar

/-- The integral test of Appendix A.5 for (2.5) at `ν = 42`: the Bernstein coefficients in
`(η, ξ, B)`, of degrees `(42, 86, 130)`, pass on a subdivision of `[0, 1]²` in `(ξ, B)`. -/
def Ineq25Check : Prop := D4Packing.Scalar.Dep.ineq25Test 42 = true

end D4Packing.Scalar
