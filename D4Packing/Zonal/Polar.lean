/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Zonal.Volume

/-!
# The polar quadratic forms

The quadratic forms `polar a b z u = z · detP a b + vecP (a + ub)` in the variables
`v₁, v₂, e₁, e₂` of `Model`, where `detP a b = T₁(a)T₂(b) − T₁(b)T₂(a)` and
`vecP x = T₁(x) e₁ + T₂(x) e₂`; `bar` conjugates the coefficients. For orthogonal pairs the forms
`bar (polar a b z u)` and `polar c d 1 v` have the block matrices built from `leftD (prodQ a b) z`
and `rightD (prodQ c d)` (`left_quad`, `right_quad`).
-/
noncomputable section
namespace D4Packing.Zonal
open D4Packing.SliceKernel Matrix MvPolynomial
open scoped Matrix ComplexConjugate
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

/-- `T₁(a)T₂(b) − T₁(b)T₂(a)`. -/
def detP (a b : R4) : P4 := T1 a * T2 b - T1 b * T2 a
/-- `T₁(a) e₁ + T₂(a) e₂`. -/
def vecP (a : R4) : P4 := T1 a * X 2 + T2 a * X 3
/-- The polar form `z · detP a b + vecP (a + ub)`. -/
def polar (a b : R4) (z u : ℝ) : P4 := C (z:ℂ) * detP a b + vecP (lin a b u)
/-- Complex conjugation of the coefficients. -/
def bar := MvPolynomial.map (starRingEnd ℂ) (σ := Fin 4)

/-- The quadratic form `r v₁² + s v₁v₂ + t v₂² + (Q₀₀ v₁ + Q₁₀ v₂) e₁ + (Q₀₁ v₁ + Q₁₁ v₂) e₂`. -/
def shape (r s t : ℂ) (Q : Two) : P4 :=
  C r * X 0^2 + C s * X 0 * X 1 + C t * X 1^2 +
    ((C (Q 0 0) * X 0 + C (Q 1 0) * X 1)*X 2 +
      (C (Q 0 1) * X 0 + C (Q 1 1) * X 1)*X 3)

theorem shape_quad (r s t : ℂ) (Q : Two) :
    Quad (shape r s t Q) (assemble !![2*r,s;s,2*t] Q) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [assemble]
  · intro i
    fin_cases i <;>
      simp [shape, map_ofNat, assemble, Fin.sum_univ_four, pderiv_mul, pderiv_pow, pderiv_X,
        Pi.single_apply] <;> ring
  · simp [shape, Fin.sum_univ_four, pderiv_mul, pderiv_pow, pderiv_X, Pi.single_apply]
    ring

theorem detP_eq {a b : R4} (h : dot a b = 0) :
    detP a b = C (-(prodQ a b) 1 0)*X 0^2 +
      C (2*(prodQ a b) 0 0)*X 0*X 1 + C ((prodQ a b) 0 1)*X 1^2 := by
  have e : 2*(prodQ a b) 0 0 = (prodQ a b) 0 0 - (prodQ a b) 1 1 := by
    rw [prod_traceless h]
    ring
  rw [e]
  simp [detP, T1, T2, prodQ, spin, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]
  ring

theorem vecP_lin (a b : R4) (u : ℝ) : vecP (lin a b u) = vecP a + C (u:ℂ) * vecP b := by
  simp [vecP, T1, T2, al, be, lin]
  ring

theorem polar_shape {a b : R4} (h : dot a b = 0) (z u : ℝ) :
    polar a b z u =
      shape (-(z:ℂ)*(prodQ a b) 1 0) (2*z*(prodQ a b) 0 0) (z*(prodQ a b) 0 1)
        (spin (lin a b u))ᵀ := by
  rw [polar, detP_eq h]
  simp [shape, vecP, T1, T2, spin]
  ring

theorem right_quad {c d : R4} (h : dot c d = 0) (v : ℝ) :
    Quad (polar c d 1 v) (assemble (rightD (prodQ c d)) (spin (lin c d v))ᵀ) := by
  rw [polar_shape h]
  simpa [rightD, neg_mul, mul_assoc] using
    shape_quad (-(prodQ c d) 1 0) (2*(prodQ c d) 0 0) ((prodQ c d) 0 1) (spin (lin c d v))ᵀ

theorem left_quad {a b : R4} (h : dot a b = 0) (z u : ℝ) :
    Quad (bar (polar a b z u))
      (assemble (leftD (prodQ a b) z) (spin (lin a b u))ᴴ) := by
  have e (i j : Fin 2) : conj ((prodQ a b) i j) = - (prodQ a b) j i := by
    simpa using congrArg (fun M : Two => M j i) (prod_anti h)
  rw [polar_shape h]
  have eq : bar (shape (-(z:ℂ)*(prodQ a b) 1 0) (2*z*(prodQ a b) 0 0)
      (z*(prodQ a b) 0 1) (spin (lin a b u))ᵀ) =
      shape (z*(prodQ a b) 0 1) (-2*z*(prodQ a b) 0 0)
        (-(z:ℂ)*(prodQ a b) 1 0) (spin (lin a b u))ᴴ := by
    simp [shape, bar, e, map_ofNat] <;> ring
  rw [eq]
  simpa [leftD, mul_assoc] using shape_quad (z*(prodQ a b) 0 1) (-2*z*(prodQ a b) 0 0)
    (-(z:ℂ)*(prodQ a b) 1 0) (spin (lin a b u))ᴴ

end D4Packing.Zonal
