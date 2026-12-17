/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
module

public import Mathlib
public import D4Packing.StatementDefs

@[expose] public section

namespace D4Packing.Comparison

open D4Packing PackingBounds Real

/-- Theorem 1.1 of *The sphere packing problem in dimension 4*. -/
theorem theorem_1_1 (a : Hypotheses.CertificateChecks) (b : Radial.TammesValues) :
    (∀ S : SpherePacking 4, S.separation = 2 → S.density ≤ ENNReal.ofReal (π ^ 2 / 16)) ∧
      ∃ S : SpherePacking 4, S.centers = D4set ∧ S.separation = 2 ∧
        S.density = ENNReal.ofReal (π ^ 2 / 16) := by
  sorry

/-- Theorem 1.1 in the form of the sphere packing constant of Sphere-Packing-Lean. -/
theorem spherePackingConstant_four (a : Hypotheses.CertificateChecks) (b : Radial.TammesValues) :
    SpherePackingConstant 4 = ENNReal.ofReal (π ^ 2 / 16) := by
  sorry

/-- Theorem 1.2 of *The sphere packing problem in dimension 4*. -/
theorem theorem_1_2 (a : Hypotheses.CertificateChecks) (b : Radial.TammesValues) :
    ∀ S : PeriodicSpherePacking 4, S.separation = 2 →
      S.density = ENNReal.ofReal (π ^ 2 / 16) →
      ∃ (C : E4) (T : E4 ≃ₗᵢ[ℝ] E4), LinearMap.det T.toLinearEquiv.toLinearMap = 1 ∧
        S.centers = (fun v => C + T v) '' D4set := by
  sorry

/-- Corollary 1.3 of *The sphere packing problem in dimension 4*. -/
theorem corollary_1_3 (a : Hypotheses.CertificateChecks) :
    ∀ X : Set E4, X.Nonempty → (∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2 ≤ dist x y) →
      (∀ p ∈ X, {y ∈ X | dist p y = 2}.ncard = 24) →
      ∃ (C : E4) (T : E4 ≃ₗᵢ[ℝ] E4), LinearMap.det T.toLinearEquiv.toLinearMap = 1 ∧
        X = (fun v => C + T v) '' D4set := by
  sorry

/-- Theorem 1.4 of *The sphere packing problem in dimension 4*. -/
theorem theorem_1_4 (a : Hypotheses.CertificateChecks) (b : Radial.TammesValues) :
    (∀ Y : Set E4, (∀ y ∈ Y, 2 ≤ ‖y‖) → (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → 2 ≤ dist x y) →
      (Function.support (fun y : Y => K1 ‖(y : E4)‖)).Finite ∧ ∑' y : Y, K1 ‖(y : E4)‖ ≤ 24) ∧
    ((∀ x ∈ D4set, x ≠ 0 → 2 ≤ ‖x‖) ∧ {x ∈ D4set | ‖x‖ = 2}.ncard = 24 ∧
      (∀ x ∈ {x ∈ D4set | ‖x‖ = 2}, ∀ y ∈ {x ∈ D4set | ‖x‖ = 2}, x ≠ y → 2 ≤ dist x y) ∧
      ∑' y : {x ∈ D4set | ‖x‖ = 2}, K1 ‖(y : E4)‖ = 24) ∧
    (∀ Y : Set E4, (∀ y ∈ Y, 2 ≤ ‖y‖) → (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → 2 ≤ dist x y) →
      ∑' y : Y, K1 ‖(y : E4)‖ = 24 → {y ∈ Y | ‖y‖ = 2}.ncard = 24 ∧ ∀ y ∈ Y, ‖y‖ ≠ 2 → ζ ≤ ‖y‖) := by
  sorry

/-- Corollary 2.10 of *The sphere packing problem in dimension 4*. -/
theorem cor_union (a : Hypotheses.CertificateChecks) (b : Radial.TammesValues) (Y : Finset E4)
    (hsep : ∀ p ∈ Y, ∀ p' ∈ Y, p ≠ p' → 2 ≤ dist p p') :
    8 * (Y.card : ℝ) ≤ MeasureTheory.volume.real (⋃ p ∈ Y, Metric.ball p √2) ∧
      8 * (Y.card : ℝ) + 379 / 2400 * ∑ p ∈ Y, (24 - ∑ p' ∈ Y.erase p, K1 (dist p p')) ≤
        MeasureTheory.volume.real (⋃ p ∈ Y, Metric.ball p √2) ∧
      ∀ p ∈ Y, 0 ≤ 24 - ∑ p' ∈ Y.erase p, K1 (dist p p') := by
  sorry

/-- If `S ⊂ {0, …, mn}⁴` has pairwise distances at least `2m`, then `8|S| ≤ (n + 2)⁴`.
This is the dimension-four analogue of Statement 2.1 of Hales's *Linchpin Theorems*
(hexagon:2610.00289v1). -/
theorem integer_box_packing_four
    (a : Hypotheses.CertificateChecks) (b : Radial.TammesValues)
    (m n : ℕ) (hm : 1 ≤ m) (S : Finset (Fin 4 → ℤ))
    (hbox : ∀ x ∈ S, ∀ i, 0 ≤ x i ∧ x i ≤ (m : ℤ) * n)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      4 * (m : ℤ) ^ 2 ≤ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 +
        (x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2) :
    8 * S.card ≤ (n + 2) ^ 4 := by
  sorry

end D4Packing.Comparison
