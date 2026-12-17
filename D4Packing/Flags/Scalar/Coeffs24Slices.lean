/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq24Ranges

/-! # Combining adjacent rows of a coefficient check -/

namespace D4Packing.Scalar

theorem okD_take_next {D : ℕ} {P : P2} {Z : List (List ℤ)} (a n b : ℕ) (hb : a + 1 = b)
    (head : okD D ((P.drop a).take 1) ((Z.drop a).take 1) = true)
    (tail : okD D ((P.drop b).take n) ((Z.drop b).take n) = true) :
    okD D ((P.drop a).take (1 + n)) ((Z.drop a).take (1 + n)) = true := by
  rw [List.take_add, List.take_add (l := Z.drop a)]
  simpa only [List.drop_drop, hb] using okD_append head tail

end D4Packing.Scalar
