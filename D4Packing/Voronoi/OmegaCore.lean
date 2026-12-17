/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib.MeasureTheory.Function.Jacobian
import D4Packing.StatementDefs

/-!
# The change of variables for the fraction `Ω` of Lemma 2.3

In coordinates `Fin 4 → ℝ` and for `h, f₂, f₃, f₄ > 0`, the map
`(s, λ, u, v) ↦ (s h, s λ f₂, s λ u f₃, s λ v f₄)` is injective on `s > 0, λ > 0` and has a lower
triangular Jacobian matrix with determinant `h f₂ f₃ f₄ s³ λ²`, so the volume of the image of a
measurable set `B ⊆ {s > 0, λ > 0}` is `∫_B h f₂ f₃ f₄ s³ λ²`. This is the first step of the
computation of `Ω` in the proof of Lemma 2.3.
-/

namespace D4Packing.Voronoi

open MeasureTheory Set

noncomputable section

/-- The map `(s, λ, u, v) ↦ (s h, s λ f₂, s λ u f₃, s λ v f₄)`. -/
def phi4 (h f2 f3 f4 : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![x 0 * h, x 0 * x 1 * f2, x 0 * x 1 * x 2 * f3, x 0 * x 1 * x 3 * f4]

/-- The Jacobian matrix of `phi4`. -/
def jac4 (h f2 f3 f4 : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![h, 0, 0, 0;
     x 1 * f2, x 0 * f2, 0, 0;
     x 1 * x 2 * f3, x 0 * x 2 * f3, x 0 * x 1 * f3, 0;
     x 1 * x 3 * f4, x 0 * x 3 * f4, 0, x 0 * x 1 * f4]

theorem hasFDerivAt_phi4 (h f2 f3 f4 : ℝ) (x : Fin 4 → ℝ) :
    HasFDerivAt (phi4 h f2 f3 f4) (Matrix.toLin' (jac4 h f2 f3 f4 x)).toContinuousLinearMap x := by
  rw [hasFDerivAt_pi']
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) x
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 4) x
  have h2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 4) x
  have h3 := hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 4) x
  have c0 : HasFDerivAt (fun y => phi4 h f2 f3 f4 y 0) ((ContinuousLinearMap.proj 0).comp
      (Matrix.toLin' (jac4 h f2 f3 f4 x)).toContinuousLinearMap) x := by
    have e : (fun y => phi4 h f2 f3 f4 y 0) = fun y => y 0 * h := by funext y; simp [phi4]
    rw [e]
    refine (h0.mul_const h).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [jac4, dotProduct, Fin.sum_univ_four]
  have c1 : HasFDerivAt (fun y => phi4 h f2 f3 f4 y 1) ((ContinuousLinearMap.proj 1).comp
      (Matrix.toLin' (jac4 h f2 f3 f4 x)).toContinuousLinearMap) x := by
    have e : (fun y => phi4 h f2 f3 f4 y 1) = fun y => y 0 * y 1 * f2 := by funext y; simp [phi4]
    rw [e]
    refine ((h0.mul h1).mul_const f2).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [jac4, dotProduct, Fin.sum_univ_four]; ring
  have c2 : HasFDerivAt (fun y => phi4 h f2 f3 f4 y 2) ((ContinuousLinearMap.proj 2).comp
      (Matrix.toLin' (jac4 h f2 f3 f4 x)).toContinuousLinearMap) x := by
    have e : (fun y => phi4 h f2 f3 f4 y 2) = fun y => y 0 * y 1 * y 2 * f3 := by
      funext y; simp [phi4]
    rw [e]
    refine (((h0.mul h1).mul h2).mul_const f3).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [jac4, dotProduct, Fin.sum_univ_four]; ring
  have c3 : HasFDerivAt (fun y => phi4 h f2 f3 f4 y 3) ((ContinuousLinearMap.proj 3).comp
      (Matrix.toLin' (jac4 h f2 f3 f4 x)).toContinuousLinearMap) x := by
    have e : (fun y => phi4 h f2 f3 f4 y 3) = fun y => y 0 * y 1 * y 3 * f4 := by
      funext y; simp [phi4]
    rw [e]
    refine (((h0.mul h1).mul h3).mul_const f4).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [jac4, dotProduct, Fin.sum_univ_four]; ring
  intro i
  fin_cases i
  exacts [c0, c1, c2, c3]

theorem det_jac4 (h f2 f3 f4 : ℝ) (x : Fin 4 → ℝ) :
    ((Matrix.toLin' (jac4 h f2 f3 f4 x)).toContinuousLinearMap).det =
      h * f2 * f3 * f4 * (x 0 ^ 3 * x 1 ^ 2) := by
  rw [ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap, LinearMap.det_toLin',
    Matrix.det_succ_row_zero]
  simp [jac4, Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix]
  ring

theorem injOn_phi4 {h f2 f3 f4 : ℝ} (hh : h ≠ 0) (h2 : f2 ≠ 0) (h3 : f3 ≠ 0) (h4 : f4 ≠ 0) :
    InjOn (phi4 h f2 f3 f4) {x | 0 < x 0 ∧ 0 < x 1} := by
  intro x hx y hy hxy
  have e0 := congrFun hxy 0
  have e1 := congrFun hxy 1
  have e2 := congrFun hxy 2
  have e3 := congrFun hxy 3
  simp only [phi4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at e0 e1 e2 e3
  have hx0 : x 0 = y 0 := mul_right_cancel₀ hh e0
  have p0 : x 0 ≠ 0 := hx.1.ne'
  have p1 : x 1 ≠ 0 := hx.2.ne'
  have hx1 : x 1 = y 1 := by
    rw [hx0] at e1 p0
    exact mul_left_cancel₀ p0 (mul_right_cancel₀ h2 e1)
  have p01 : x 0 * x 1 ≠ 0 := mul_ne_zero p0 p1
  rw [hx0, hx1] at p01
  rw [hx0, hx1] at e2 e3
  have hx2 : x 2 = y 2 := mul_left_cancel₀ p01 (mul_right_cancel₀ h3 e2)
  have hx3 : x 3 = y 3 := mul_left_cancel₀ p01 (mul_right_cancel₀ h4 e3)
  funext i
  fin_cases i
  · exact hx0
  · exact hx1
  · exact hx2
  · exact hx3

/-- The change of variables for `Ω` in the proof of Lemma 2.3. -/
theorem volume_image_phi4 {h f2 f3 f4 : ℝ} (hh : 0 < h) (h2 : 0 < f2) (h3 : 0 < f3) (h4 : 0 < f4)
    {B : Set (Fin 4 → ℝ)} (hB : MeasurableSet B) (hB0 : B ⊆ {x | 0 < x 0 ∧ 0 < x 1}) :
    volume (phi4 h f2 f3 f4 '' B) =
      ∫⁻ x in B, ENNReal.ofReal (h * f2 * f3 * f4 * (x 0 ^ 3 * x 1 ^ 2)) := by
  have H := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hB
    (fun x _ => (hasFDerivAt_phi4 h f2 f3 f4 x).hasFDerivWithinAt)
    ((injOn_phi4 hh.ne' h2.ne' h3.ne' h4.ne').mono hB0) (fun _ => 1)
  simp only [mul_one, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    one_mul] at H
  rw [H]
  refine setLIntegral_congr_fun hB fun x hx => ?_
  have hx' := hB0 hx
  rw [det_jac4, abs_of_nonneg]
  have := hx'.1.le
  positivity

end

end D4Packing.Voronoi
