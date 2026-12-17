/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Reduction.Defs

/-!
# The Bernstein bound for the contraction of Lemma 3.3

`ContractBernsteinCheck` is the coefficient condition for the upper bound in the
proof of Lemma 3.3. The checks for Propositions 3.5, 3.7 and 3.8 are in
`D4Packing.StatementDefs`.
-/

namespace D4Packing.Reduction

open Real Finset D4Packing.PackingBounds

/-! ## Lemma 3.3 -/

/-- The polynomial `(1 − 2γr₀)²(1 − t²) − (1 + τ − 2tr₀)²(1 − γ²)`, `t = γ + D(τ)`, of the proof of
Lemma 3.3. -/
noncomputable def contractPoly (τ γ : ℝ) : ℝ :=
  (1 - 2 * γ * r0) ^ 2 * (1 - (γ + D τ) ^ 2) - (1 + τ - 2 * (γ + D τ) * r0) ^ 2 * (1 - γ ^ 2)

/-- For `0 ≤ τ ≤ 0.206` and `0 ≤ η ≤ 1`, with `γ = r₀ + η((1 + τ)/(2r₀) − D(τ) − r₀)`, the
polynomial `contractPoly τ γ` is nonnegative, as the proof of Lemma 3.3 shows from its Bernstein
coefficients in `(τ/0.206, η)` after division by `τ`. -/
def ContractBernsteinCheck : Prop :=
  ∀ τ η : ℝ, 0 ≤ τ → τ ≤ 0.206 → 0 ≤ η → η ≤ 1 →
    0 ≤ contractPoly τ (r0 + η * ((1 + τ) / (2 * r0) - D τ - r0))

/-! ## Lemma 3.4: its hypotheses for given data -/

/-! ## Proposition 3.5 -/


/-! ## Proposition 3.7: the three tests, for given data -/

/-! ## Proposition 3.8 -/


end D4Packing.Reduction
