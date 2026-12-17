/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.SignTest24.Rows

/-! # The Bernstein subdivision rules -/

namespace D4Packing.Scalar

theorem chk2_of_bern2 {P : List (List ℤ)} (f : ℕ) (d : Bool) (h : bern2 P = true) :
    chk2 f d P = true := by
  cases f with
  | zero => exact h
  | succ f => simp only [chk2, h, Bool.true_or]

theorem chk2_of_x_halves {f : ℕ} {P : List (List ℤ)}
    (left : chk2 f false (hxL P) = true) (right : chk2 f false (hxR P) = true) :
    chk2 (f + 1) true P = true := by
  change (bern2 P || (chk2 f false (hxL P) && chk2 f false (hxR P))) = true
  simp only [left, right, Bool.and_self, Bool.or_true]

theorem chk2_of_y_halves {f : ℕ} {P : List (List ℤ)}
    (left : chk2 f true (hyL P) = true) (right : chk2 f true (hyR P) = true) :
    chk2 (f + 1) false P = true := by
  change (bern2 P || (chk2 f true (hyL P) && chk2 f true (hyR P))) = true
  simp only [left, right, Bool.and_self, Bool.or_true]

end D4Packing.Scalar
