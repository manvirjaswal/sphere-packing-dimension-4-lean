/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib.Data.List.Basic

/-! # Equality of successive list slices -/

namespace D4Packing.Scalar

theorem eq_of_drop_slices {α : Type*} {P Q : List α} (a n b : ℕ) (hb : a + n = b)
    (first : (P.drop a).take n = (Q.drop a).take n) (rest : P.drop b = Q.drop b) :
    P.drop a = Q.drop a := by
  rw [← List.take_append_drop n (P.drop a), ← List.take_append_drop n (Q.drop a)]
  simp only [List.drop_drop, hb, first, rest]

end D4Packing.Scalar
