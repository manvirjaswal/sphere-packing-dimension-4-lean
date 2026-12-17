/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Bern2

namespace D4Packing.Scalar

/-- A row passes the sign test when its Bernstein coefficients are nonnegative. -/
def bernsteinRowOK (r : List ℤ) : Bool :=
  (toB zadd 0 r).all (fun c => decide (0 ≤ c))

/-- The rows from `a` on pass if the rows in `[a, b)` and the rows from `b` on pass. -/
theorem bernsteinRows_drop {rows : List (List ℤ)} (a n b : ℕ) (hb : a + n = b)
    (h : ((rows.drop a).take n).all bernsteinRowOK = true)
    (rest : (rows.drop b).all bernsteinRowOK = true) :
    (rows.drop a).all bernsteinRowOK = true := by
  rw [← List.take_append_drop n (rows.drop a)]
  simp only [List.all_append, List.drop_drop, hb, h, rest, Bool.and_self]

end D4Packing.Scalar
