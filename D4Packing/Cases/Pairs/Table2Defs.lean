/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.Vertex

/-!
# The slices of Table 2

The data of a slice of Table 2 (`Slice241`) and the hypotheses of Lemma 6.5 for it (`Good241`).
-/

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

/-- `K₁(s) = P(s − 2)` for `2 ≤ s ≤ 2.572729` (Lemma 2.1), in the form used by `simp` with a
discharger. -/
theorem K1_P' {s : ℝ} (h2 : 2 ≤ s) (hs : s ≤ 2.572729) : K1 s = P (s - 2) :=
  K1_eq_P_of_lt h2 (by linarith [ζ_bounds.1])

/-- A slice of Table 2: the norm of the pole in `[ℓ, R]`, the numbers `d`, `ū` (`h`), `a`, `b` of
(6.1) and (6.2), and `j = ⌊d/δ̄⌋`, `δ̄ = 0.11525`. -/
structure Slice241 where
  ℓ : ℝ
  R : ℝ
  d : ℝ
  h : ℝ
  a : ℝ
  b : ℝ
  j : ℕ

/-- The hypotheses of Lemma 6.5 for a slice, with `N = 24` and `I = 2.11525`, among them (6.1); and
`j δ̄ < d < (j + 1) δ̄` and `2 ≤ ℓ ≤ R`. -/
def Good241 (e : Slice241) : Prop :=
  2 ≤ e.R ∧ e.R ≤ 2.64 ∧ 0 < e.d ∧ 0 < e.h ∧ 0 < e.a ∧ 0 < e.b ∧
    min e.d (2.11525 - 2) ≤ e.h * e.d ∧ 1 ≤ (24 : ℝ) * e.h ∧ e.d / 4 ≤ e.a ∧
    e.d * (1 + (4 - e.R ^ 2) / (2 * (2 + min e.d (2.11525 - 2)))) ≤ 2 * e.R * e.b ∧
    (e.j : ℝ) * 0.11525 < e.d ∧ e.d < ((e.j : ℝ) + 1) * 0.11525 ∧ 2 ≤ e.ℓ ∧ e.ℓ ≤ e.R

end D4Packing.CasePairs
