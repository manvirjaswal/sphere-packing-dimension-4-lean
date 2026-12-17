/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib.MeasureTheory.Function.Jacobian
import D4Packing.StatementDefs

/-!
# The change of variables for the fraction `Θ`

For the formula for `Θ` in Lemma 2.3: in `ℝ³` (coordinates `Fin 3 → ℝ`), for `f₂, f₃, f₄ > 0`, the
map `(r, u, v) ↦ (r f₂, r u f₃, r v f₄)` is injective on `r > 0` and has a lower triangular Jacobian
matrix with determinant `f₂ f₃ f₄ r²`; so the volume of the image of a measurable set
`A ⊆ {r > 0}` is `∫_A f₂ f₃ f₄ r²`.
-/

namespace D4Packing.Voronoi

open MeasureTheory Set

noncomputable section

/-- The map `(r, u, v) ↦ (r f₂, r u f₃, r v f₄)` of `ℝ³`. -/
def phi3 (f2 f3 f4 : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ := ![x 0 * f2, x 0 * x 1 * f3, x 0 * x 2 * f4]

/-- The Jacobian matrix of `phi3` at `x`. -/
def jac3 (f2 f3 f4 : ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![f2, 0, 0; x 1 * f3, x 0 * f3, 0; x 2 * f4, 0, x 0 * f4]

theorem hasFDerivAt_phi3 (f2 f3 f4 : ℝ) (x : Fin 3 → ℝ) :
    HasFDerivAt (phi3 f2 f3 f4) (Matrix.toLin' (jac3 f2 f3 f4 x)).toContinuousLinearMap x := by
  rw [hasFDerivAt_pi']
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) x
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) x
  have h2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) x
  have c0 : HasFDerivAt (fun y => phi3 f2 f3 f4 y 0) ((ContinuousLinearMap.proj 0).comp
      (Matrix.toLin' (jac3 f2 f3 f4 x)).toContinuousLinearMap) x := by
    have e : (fun y => phi3 f2 f3 f4 y 0) = fun y => y 0 * f2 := by funext y; simp [phi3]
    rw [e]
    refine (h0.mul_const f2).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [jac3, dotProduct, Fin.sum_univ_three]
  have c1 : HasFDerivAt (fun y => phi3 f2 f3 f4 y 1) ((ContinuousLinearMap.proj 1).comp
      (Matrix.toLin' (jac3 f2 f3 f4 x)).toContinuousLinearMap) x := by
    have e : (fun y => phi3 f2 f3 f4 y 1) = fun y => y 0 * y 1 * f3 := by funext y; simp [phi3]
    rw [e]
    refine ((h0.mul h1).mul_const f3).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [jac3, dotProduct, Fin.sum_univ_three]; ring
  have c2 : HasFDerivAt (fun y => phi3 f2 f3 f4 y 2) ((ContinuousLinearMap.proj 2).comp
      (Matrix.toLin' (jac3 f2 f3 f4 x)).toContinuousLinearMap) x := by
    have e : (fun y => phi3 f2 f3 f4 y 2) = fun y => y 0 * y 2 * f4 := by funext y; simp [phi3]
    rw [e]
    refine ((h0.mul h2).mul_const f4).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [jac3, dotProduct, Fin.sum_univ_three]; ring
  intro i
  fin_cases i
  exacts [c0, c1, c2]

theorem det_jac3 (f2 f3 f4 : ℝ) (x : Fin 3 → ℝ) :
    ((Matrix.toLin' (jac3 f2 f3 f4 x)).toContinuousLinearMap).det = f2 * f3 * f4 * x 0 ^ 2 := by
  rw [ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap, LinearMap.det_toLin',
    Matrix.det_fin_three]
  simp [jac3]
  ring

theorem injOn_phi3 {f2 f3 f4 : ℝ} (h2 : f2 ≠ 0) (h3 : f3 ≠ 0) (h4 : f4 ≠ 0) :
    InjOn (phi3 f2 f3 f4) {x | 0 < x 0} := by
  intro x hx y hy hxy
  have e0 := congrFun hxy 0
  have e1 := congrFun hxy 1
  have e2 := congrFun hxy 2
  simp only [phi3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at e0 e1 e2
  have hx0 : x 0 = y 0 := mul_right_cancel₀ h2 e0
  have hx0' : x 0 ≠ 0 := (show 0 < x 0 from hx).ne'
  have hx1 : x 1 = y 1 := by
    rw [hx0] at e1 hx0'
    exact mul_left_cancel₀ hx0' (mul_right_cancel₀ h3 e1)
  have hx2 : x 2 = y 2 := by
    rw [hx0] at e2 hx0'
    exact mul_left_cancel₀ hx0' (mul_right_cancel₀ h4 e2)
  funext i
  fin_cases i
  · exact hx0
  · exact hx1
  · exact hx2

/-- The change of variables for `Θ`: the image of `A` has volume `∫_A f₂ f₃ f₄ r²`. -/
theorem volume_image_phi3 {f2 f3 f4 : ℝ} (h2 : 0 < f2) (h3 : 0 < f3) (h4 : 0 < f4)
    {A : Set (Fin 3 → ℝ)} (hA : MeasurableSet A) (hA0 : A ⊆ {x | 0 < x 0}) :
    volume (phi3 f2 f3 f4 '' A) = ∫⁻ x in A, ENNReal.ofReal (f2 * f3 * f4 * x 0 ^ 2) := by
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA
    (fun x _ => (hasFDerivAt_phi3 f2 f3 f4 x).hasFDerivWithinAt)
    ((injOn_phi3 h2.ne' h3.ne' h4.ne').mono hA0) (fun _ => 1)
  simp only [mul_one, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    one_mul] at h
  rw [h]
  refine setLIntegral_congr_fun hA fun x _ => ?_
  rw [det_jac3, abs_of_nonneg (by positivity)]

end

end D4Packing.Voronoi
