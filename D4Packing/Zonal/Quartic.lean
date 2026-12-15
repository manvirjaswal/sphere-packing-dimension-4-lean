/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Zonal.Moments

/-!
# The characteristic polynomial of a `4 × 4` matrix

Newton's identities for a complex `4 × 4` matrix `M`: its characteristic polynomial is
`x⁴ + a x³ + b x² + c x + d` with `a`, `b`, `c` given by the traces of `M`, `M²`, `M³` and
`d = det M` (`newton`); conversely the traces are given by the coefficients (`traces`); and
`M⁴ + aM³ + bM² + cM + d = 0` (`cayley`).
-/

noncomputable section
namespace D4Packing.Zonal
open Matrix Polynomial
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

/-- The monic quartic `x⁴ + a x³ + b x² + c x + d`. -/
def quart (a b c d : ℂ) : ℂ[X] := X^4 + C a * X^3 + C b * X^2 + C c * X + C d

theorem det4 (A : Mat) : A.det =
    A 0 0 * (A 1 1*A 2 2*A 3 3 - A 1 1*A 2 3*A 3 2 - A 1 2*A 2 1*A 3 3 +
      A 1 2*A 2 3*A 3 1 + A 1 3*A 2 1*A 3 2 - A 1 3*A 2 2*A 3 1)
    - A 0 1 * (A 1 0*A 2 2*A 3 3 - A 1 0*A 2 3*A 3 2 - A 1 2*A 2 0*A 3 3 +
      A 1 2*A 2 3*A 3 0 + A 1 3*A 2 0*A 3 2 - A 1 3*A 2 2*A 3 0)
    + A 0 2 * (A 1 0*A 2 1*A 3 3 - A 1 0*A 2 3*A 3 1 - A 1 1*A 2 0*A 3 3 +
      A 1 1*A 2 3*A 3 0 + A 1 3*A 2 0*A 3 1 - A 1 3*A 2 1*A 3 0)
    - A 0 3 * (A 1 0*A 2 1*A 3 2 - A 1 0*A 2 2*A 3 1 - A 1 1*A 2 0*A 3 2 +
      A 1 1*A 2 2*A 3 0 + A 1 2*A 2 0*A 3 1 - A 1 2*A 2 1*A 3 0) := by
  rw [det_succ_row_zero, Fin.sum_univ_four]
  simp only [det_fin_three, submatrix_apply]
  norm_num [Fin.succAbove, Fin.lt_def, Fin.succ, Fin.castSucc]
  <;> ring

theorem newton (M : Mat) : M.charpoly = quart (-M.trace)
    ((M.trace^2 - (M^2).trace)/2)
    ((-M.trace^3 + 3*M.trace*(M^2).trace - 2*(M^3).trace)/6) M.det := by
  apply Polynomial.funext
  intro x
  rw [eval_charpoly, det4, quart, det4]
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, Matrix.sub_apply, scalar_apply,
    diagonal_apply, Matrix.trace, diag_apply, pow_two, pow_succ M 2, Matrix.mul_apply,
    Fin.sum_univ_four, Matrix.one_apply]
  norm_num
  ring

theorem traces {M : Mat} {a b c d : ℂ} (h : M.charpoly = quart a b c d) :
    M.trace = -a ∧ (M^2).trace = a^2 - 2*b ∧
    (M^3).trace = -a^3 + 3*a*b - 3*c := by
  rw [newton] at h
  have h1 := congrArg (fun p : ℂ[X] => p.coeff 3) h
  have h2 := congrArg (fun p : ℂ[X] => p.coeff 2) h
  have h3 := congrArg (fun p : ℂ[X] => p.coeff 1) h
  norm_num [quart, coeff_X_pow, coeff_C_mul, coeff_C] at h1 h2 h3
  have t : M.trace = -a := by linear_combination -h1
  rw [t] at h2 h3
  have u : (M^2).trace = a^2 - 2*b := by linear_combination -2*h2
  rw [u] at h3
  exact ⟨t, u, by linear_combination -3*h3⟩

theorem cayley {M : Mat} {a b c d : ℂ} (h : M.charpoly = quart a b c d) :
    M^4 + a • M^3 + b • M^2 + c • M + d • (1:Mat) = 0 := by
  have e := aeval_self_charpoly M
  rw [h, quart] at e
  simpa only [map_add, map_mul, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
    Matrix.smul_mul, one_mul] using e

end D4Packing.Zonal
