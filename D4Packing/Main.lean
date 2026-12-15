/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Parts
import D4Packing.Basic.Scaling

/-!
# The main theorems

Theorems 1.1, 1.2 and 1.4 and Corollaries 1.3 and 2.10 of the paper, in the paper's order, with
Theorem 1.1 also in the form `SpherePackingConstant 4 = π²/16`. Each statement is written out in the
theorem itself.

Every theorem takes the paper's certificate checks as a hypothesis,
`a : Hypotheses.CertificateChecks`, the 34 propositions of HYPOTHESES.md: fourteen are finite tests
on rational or integer data (ten of them say that such data exist), and twenty say that real data
exist with inequalities at every point of real intervals. Lean checks none of them. All but
Corollary 1.3 also take `b : Radial.TammesValues`, the two published bounds on spherical codes in
`ℝ³` that the paper cites.
These are hypotheses, not axioms: `#print axioms` on each theorem lists `propext`,
`Classical.choice` and `Quot.sound` only.

Theorem 1.1 is proved as in the paper, from Corollary 2.10 and Theorem 1.4. The parts these proofs
use (the volume inequality (1.2) for periodic packing sets, the statements behind Theorem 1.4, and
the three parts of Theorem 1.4) are in `D4Packing/Parts.lean`.
-/

namespace D4Packing

open PackingBounds Real

/-- **Theorem 1.1.** Every packing of unit balls in `ℝ⁴` has upper density at most `π²/16`, and the
lattice packing `√2 D₄` attains this bound. -/
theorem theorem_1_1 (a : Hypotheses.CertificateChecks) (b : Radial.TammesValues) :
    (∀ S : SpherePacking 4, S.separation = 2 → S.density ≤ ENNReal.ofReal (π ^ 2 / 16)) ∧
      ∃ S : SpherePacking 4, S.centers = D4set ∧ S.separation = 2 ∧
        S.density = ENNReal.ofReal (π ^ 2 / 16) :=
  Hypotheses.theorem_1_1 a b zonal

/-- **Theorem 1.1, for balls of any radius.** The sphere packing constant of `ℝ⁴`, the supremum of
the densities of all sphere packings in `ℝ⁴`, is `π²/16`. -/
theorem spherePackingConstant_four (a : Hypotheses.CertificateChecks) (b : Radial.TammesValues) :
    SpherePackingConstant 4 = ENNReal.ofReal (π ^ 2 / 16) := by
  obtain ⟨hbound, S₀, -, -, hS₀⟩ := theorem_1_1 a b
  unfold SpherePackingConstant
  apply le_antisymm
  · refine iSup_le fun S => ?_
    have hc : 0 < 2 / S.separation := div_pos two_pos S.separation_pos
    have hsep : (S.scale hc).separation = 2 := by
      have := S.separation_pos.ne'
      show 2 / S.separation * S.separation = 2
      field_simp
    rw [← SpherePacking.scale_density (by norm_num) S hc]
    exact hbound _ hsep
  · rw [← hS₀]
    exact le_iSup (fun S : SpherePacking 4 => S.density) S₀

/-- **Theorem 1.2.** A periodic packing of unit balls in `ℝ⁴` with density exactly `π²/16` is a
translate of `S√2D₄` for some rotation `S` of `ℝ⁴`. (Here the rotation is `T` and the translation is
by `C`.) -/
theorem theorem_1_2 (a : Hypotheses.CertificateChecks) (b : Radial.TammesValues) :
    ∀ S : PeriodicSpherePacking 4, S.separation = 2 →
      S.density = ENNReal.ofReal (π ^ 2 / 16) →
      ∃ (C : E4) (T : E4 ≃ₗᵢ[ℝ] E4), LinearMap.det T.toLinearEquiv.toLinearMap = 1 ∧
        S.centers = (fun v => C + T v) '' D4set := by
  obtain ⟨hn, hm, h33, hcases⟩ := count_inputs a b
  exact PeriodicEquality.thm_unique_of_volume_count (volume a.scalar)
    (thm_count hn hm h33 hcases) (Wcount_eq_24_contacts hn hm h33 hcases)
    (Hypotheses.contacts a.pole zonal)

/-- **Corollary 1.3.** A nonempty packing of unit balls in `ℝ⁴` in which every ball touches exactly
`24` others is a translate of `S√2D₄` for some rotation `S` of `ℝ⁴`. (Here the centers are `X`, the
rotation is `T` and the translation is by `C`.) -/
theorem corollary_1_3 (a : Hypotheses.CertificateChecks) :
    ∀ X : Set E4, X.Nonempty → (∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2 ≤ dist x y) →
      (∀ p ∈ X, {y ∈ X | dist p y = 2}.ncard = 24) →
      ∃ (C : E4) (T : E4 ≃ₗᵢ[ℝ] E4), LinearMap.det T.toLinearEquiv.toLinearMap = 1 ∧
        X = (fun v => C + T v) '' D4set :=
  Hypotheses.contacts a.pole zonal

/-- **Theorem 1.4.** Let `Y ⊂ ℝ⁴` be a set with `|y| ≥ 2` for every `y ∈ Y` and `|y − y'| ≥ 2` for
all distinct `y, y' ∈ Y`. Then `Σ_{y∈Y} K₁(|y|) ≤ 24` (a finite sum). The bound is attained by the
`24` shortest nonzero vectors of `√2D₄`, and equality holds only when exactly `24` points of `Y`
have norm `2` and no other point of `Y` has norm less than `ζ`. -/
theorem theorem_1_4 (a : Hypotheses.CertificateChecks) (b : Radial.TammesValues) :
    (∀ Y : Set E4, (∀ y ∈ Y, 2 ≤ ‖y‖) → (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → 2 ≤ dist x y) →
      (Function.support (fun y : Y => K1 ‖(y : E4)‖)).Finite ∧ ∑' y : Y, K1 ‖(y : E4)‖ ≤ 24) ∧
    ((∀ x ∈ D4set, x ≠ 0 → 2 ≤ ‖x‖) ∧ {x ∈ D4set | ‖x‖ = 2}.ncard = 24 ∧
      (∀ x ∈ {x ∈ D4set | ‖x‖ = 2}, ∀ y ∈ {x ∈ D4set | ‖x‖ = 2}, x ≠ y → 2 ≤ dist x y) ∧
      ∑' y : {x ∈ D4set | ‖x‖ = 2}, K1 ‖(y : E4)‖ = 24) ∧
    (∀ Y : Set E4, (∀ y ∈ Y, 2 ≤ ‖y‖) → (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → 2 ≤ dist x y) →
      ∑' y : Y, K1 ‖(y : E4)‖ = 24 → {y ∈ Y | ‖y‖ = 2}.ncard = 24 ∧ ∀ y ∈ Y, ‖y‖ ≠ 2 → ζ ≤ ‖y‖) :=
  ⟨count_bound a b, count_attained, fun Y hr hs h => (count_equality a b Y hr hs).1 h⟩

/-- **Corollary 2.10.** Let `Y ⊂ ℝ⁴` be a finite set with `|p − p'| ≥ 2` for distinct `p, p' ∈ Y`,
and let `U = ⋃_{p∈Y} B(p, √2)`. Then `vol U ≥ 8|Y|`. More precisely,
`vol U ≥ 8|Y| + (379/2400) Σ_{p∈Y} (24 − W_Y(p))` with `W_Y(p) = Σ_{p'∈Y∖{p}} K₁(|p − p'|)`, and
every term of the sum is nonnegative. (The balls are open. The paper also assumes `Y` nonempty; the
proof does not need it.) -/
theorem cor_union (a : Hypotheses.CertificateChecks) (b : Radial.TammesValues) (Y : Finset E4)
    (hsep : ∀ p ∈ Y, ∀ p' ∈ Y, p ≠ p' → 2 ≤ dist p p') :
    8 * (Y.card : ℝ) ≤ MeasureTheory.volume.real (⋃ p ∈ Y, Metric.ball p √2) ∧
      8 * (Y.card : ℝ) + 379 / 2400 * ∑ p ∈ Y, (24 - ∑ p' ∈ Y.erase p, K1 (dist p p')) ≤
        MeasureTheory.volume.real (⋃ p ∈ Y, Metric.ball p √2) ∧
      ∀ p ∈ Y, 0 ≤ 24 - ∑ p' ∈ Y.erase p, K1 (dist p p') := by
  obtain ⟨hn, hm, h33, hcases⟩ := count_inputs a b
  exact PackingBounds.cor_union a.scalar (thm_count hn hm h33 hcases) Y hsep

end D4Packing
