/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import D4Packing.Cells.Flags.Defs

/-!
# The expectation `𝔼` on the triangle

The expectation `𝔼` of Section 2.3, the uniform probability on the triangle `0 ≤ v ≤ u ≤ 1`:
congruence, monotonicity and linearity for continuous integrands, and the moments
`𝔼 uᵐ vⁿ = 2/((n+1)(m+n+2))`.
-/

namespace D4Packing.Scalar

open D4Packing.CellBounds intervalIntegral D4Packing.PackingBounds

/-- The triangle `0 ≤ v ≤ u ≤ 1`. -/
def InTri (u v : ℝ) : Prop := 0 ≤ v ∧ v ≤ u ∧ u ≤ 1

theorem Etri_congr {φ ψ : ℝ → ℝ → ℝ} (h : ∀ u v, InTri u v → φ u v = ψ u v) : Etri φ = Etri ψ := by
  unfold Etri
  congr 1
  apply integral_congr
  intro u hu
  rw [Set.uIcc_of_le zero_le_one] at hu
  apply integral_congr
  intro v hv
  rw [Set.uIcc_of_le hu.1] at hv
  exact h u v ⟨hv.1, hv.2, hu.2⟩

/-- The inner integral as a function of the upper limit and the outer variable is continuous. -/
theorem cont_inner {φ : ℝ → ℝ → ℝ} (hφ : Continuous (Function.uncurry φ)) :
    Continuous fun u => ∫ v in (0 : ℝ)..u, φ u v := by
  have := intervalIntegral.continuous_parametric_primitive_of_continuous (μ :=
      MeasureTheory.volume) (a₀ := (0 : ℝ)) hφ
  exact this.comp (continuous_id.prodMk continuous_id)

theorem Etri_mono {φ ψ : ℝ → ℝ → ℝ} (hφ : Continuous (Function.uncurry φ))
    (hψ : Continuous (Function.uncurry ψ)) (h : ∀ u v, InTri u v → φ u v ≤ ψ u v) :
    Etri φ ≤ Etri ψ := by
  unfold Etri
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply integral_mono_on zero_le_one ((cont_inner hφ).intervalIntegrable _ _)
    ((cont_inner hψ).intervalIntegrable _ _)
  intro u hu
  apply integral_mono_on hu.1
  · exact (hφ.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  · exact (hψ.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  intro v hv
  exact h u v ⟨hv.1, hv.2, hu.2⟩

theorem Etri_add {φ ψ : ℝ → ℝ → ℝ} (hφ : Continuous (Function.uncurry φ))
    (hψ : Continuous (Function.uncurry ψ)) :
    Etri (fun u v => φ u v + ψ u v) = Etri φ + Etri ψ := by
  unfold Etri
  rw [← mul_add, ← integral_add ((cont_inner hφ).intervalIntegrable _ _)
    ((cont_inner hψ).intervalIntegrable _ _)]
  congr 1
  apply integral_congr
  intro u _
  exact integral_add ((hφ.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    ((hψ.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)

theorem Etri_smul (c : ℝ) (φ : ℝ → ℝ → ℝ) : Etri (fun u v => c * φ u v) = c * Etri φ := by
  unfold Etri
  simp only [intervalIntegral.integral_const_mul]; ring

theorem Etri_sub {φ ψ : ℝ → ℝ → ℝ} (hφ : Continuous (Function.uncurry φ))
    (hψ : Continuous (Function.uncurry ψ)) :
    Etri (fun u v => φ u v - ψ u v) = Etri φ - Etri ψ := by
  have h1 : Continuous (Function.uncurry fun u v => (-1) * ψ u v) := continuous_const.mul hψ
  have := Etri_add hφ h1
  rw [Etri_smul] at this
  simp only [neg_one_mul, ← sub_eq_add_neg] at this
  rw [this]

theorem Etri_const (c : ℝ) : Etri (fun _ _ => c) = c := by
  unfold Etri
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [intervalIntegral.integral_mul_const, integral_id]
  ring

theorem Etri_mono_pow (m n : ℕ) : Etri (fun u v =>
    u ^ m * v ^ n) = 2 / ((n + 1) * (m + n + 2)) := by
  unfold Etri
  have inner : ∀ u : ℝ, ∫ v in (0 : ℝ)..u, u ^ m * v ^ n = u ^ (m + n + 1) / (n + 1) := by
    intro u
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp; ring
  simp only [inner]
  rw [intervalIntegral.integral_div, integral_pow]
  push_cast
  field_simp
  ring

end D4Packing.Scalar
