/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Reduction.Contract
import D4Packing.Reduction.Bern
import D4Packing.Reduction.ThirtyThree
import D4Packing.Reduction.Pos
import D4Packing.Reduction.CapLemma

/-!
# The statements of Section 3 from their checks

Lemma 3.3 (`contract`, and `lem_contract_proved` for a finite set of points), Lemma 3.4
(`lem_radialcap_proved`), and Propositions 3.5, 3.7 and 3.8 (the statements `PropNear`,
`PropMixed` and `Prop33`) from their checks alone. Lemma 3.2 enters through `capHyp`, and
Lemma 4.1 through `posA` and `posB`.
-/

namespace D4Packing.Reduction

open D4Packing.PackingBounds

/-- **Lemma 3.3** (`ContractStmt`), with Lemma 3.2 from `capHyp` and the Bernstein bound of its
proof from `contractBernstein`. -/
theorem contract : ContractStmt := lem_contract capHyp contractBernstein

/-- **Lemma 3.3.** Let `z_i = h_i x_i` be points with unit vectors `x_i`, norms `h_i = |z_i|` in
`[1, 1.32]` and mutual distances at least `1`, and let `ω` be a unit vector. Then
`Σ_i 𝒢_c(h_i − 1, ⟨ω, x_i⟩) ≤ 1`. (For a finite set `Z` of points `z`, with `h = |z|` and
`x = z/|z|`.) -/
theorem lem_contract_proved (Z : Finset E4) (hZ : ∀ z ∈ Z, 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 1.32) (hsep : SepSet 1 Z)
    (ω : E4) (hω : ‖ω‖ = 1) : ∑ z ∈ Z, Gc (‖z‖ - 1) (inner ℝ ω ((‖z‖)⁻¹ • z)) ≤ 1 := by
  have h := contract Z _ _ (Config.of_finset Z 1.32 hZ hsep) ω hω
  rw [Finset.sum_coe_sort Z (fun z => Gc (‖z‖ - 1) (inner ℝ ω ((‖z‖)⁻¹ • z)))] at h
  exact h

/-- **Lemma 3.4.** Let `M₀ = [[c, bᵗ], [b, A₀]]` and `A_1, …, A_p` be positive semidefinite, let `H`
be a polynomial with `H ≥ 0` on `[0, R² − 1]`, and let `β₀, β₁` be numbers such that, for
`1 ≤ h, k ≤ R ≤ 1.32`, `2bᵗv(a) + 𝒦(a, a, 1) + H(a) + g(h) ≤ β_l` and
`𝒦(a, d, t) ≤ ½(H(a)𝒢_c(k − 1, t) + H(d)𝒢_c(h − 1, t))`, the first with `l = 0` for `h ≤ r_w` and
`l = 1` for `h ≥ r_w`, the second for `−1 ≤ t ≤ (1 + a + d)/(2hk)`. Then every finite set of points
`z` with norms `h = |z|` in `[1, R]` and mutual distances at least `1`, with `N₀` inner and `N₁`
outer points, has `Σ g(h_i) ≤ c + N₀β₀ + N₁β₁`. (The hypotheses are `RadialCapTests`; a point is
inner if `|z| ≤ r_w` and outer if `|z| > r_w`.) -/
theorem lem_radialcap_proved (X : RadialData) (H : Polynomial ℝ) {R β0 β1 : ℝ} (hR : R ≤ 1.32)
    (ht : RadialCapTests X (fun a => H.eval a) R β0 β1) (Z : Finset E4)
    (hZ : ∀ z ∈ Z, 1 ≤ ‖z‖ ∧ ‖z‖ ≤ R)
    (hsep : SepSet 1 Z) :
    ∑ z ∈ Z, g ‖z‖ ≤ X.c + ((Z.filter (fun z => ‖z‖ ≤ r_w)).card : ℝ) * β0
      + ((Z.filter (fun z => r_w < ‖z‖)).card : ℝ) * β1 :=
  lem_radialcap posA contract X H hR ht Z hZ hsep

/-- **Proposition 3.5** (`PropNear`), from its certificates (`NearCheck`). -/
theorem propNear_of_checks (hnear : NearCheck) : PropNear := prop_near posA contract hnear

/-- **Proposition 3.7** (`PropMixed`), from the certificates of its parts (a) and (b). -/
theorem propMixed_of_checks (hb : MixedACheck) (hc : MixedBCheck) : PropMixed :=
  prop_mixed posA posB contract hb hc

/-- **Proposition 3.8** (`Prop33`), from the certificates of Proposition 3.7 (a) and of
Proposition 3.8. -/
theorem prop33_of_checks (hb : MixedACheck) (h33 : ThirtyThreeCheck) : Prop33 :=
  prop_33_of posA (mixed_a posA posB contract hb 25 1.021 (by simp)) h33

end D4Packing.Reduction
