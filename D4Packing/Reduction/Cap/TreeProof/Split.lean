/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Reduction.Cap.Grid

/-! # Combining two cap checks -/

namespace D4Packing.CapLemma

theorem check_split_ok {m k : ℕ} {z : ℤ} {l r : CapTree} {lo hi : ℕ → ℤ} (hk : k < m)
    (left : check m l lo (lowerHi k z hi) = true)
    (right : check m r (upperLo k z lo) hi = true) : check m (.split k z l r) lo hi = true := by
  simp only [check, decide_eq_true hk, left, right, Bool.and_self]

end D4Packing.CapLemma
