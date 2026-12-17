/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest26.LeafL
import D4Packing.Flags.Scalar.SignTest26.LeafR

/-! # The sign test of (2.6) -/

namespace D4Packing.Scalar

theorem q6Sign_ok : chk2 8 true polyQ6Z = true :=
  chk2_of_x_halves (q6LeafL_ok) (q6LeafR_ok)

end D4Packing.Scalar
