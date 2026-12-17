/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs

/-!
# Unit vectors of `ℝ⁴` as `2 × 2` complex matrices

For `x = (x₀, x₁, x₂, x₃)` put `a = x₀ + i x₁`, `b = x₂ + i x₃` and `A x = [[a, −b̄], [b, ā]]`. For
unit vectors `x`, `y` the matrix `g = (A x)ᴴ A y` has `g + gᴴ = 2⟨x, y⟩ · 1`, `tr g = 2⟨x, y⟩` and
`det g = 1` (`A_herm`, `A_trace`, `A_det2`). These are what the proof of Lemma 4.1 (a) in
`Main.lean` uses of `x`, `y`.
-/

namespace D4Packing.KernelPSD

/-- Euclidean 4-space (the same type as `D4Packing.PackingBounds.E4`). -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The matrix `[[a, −b̄], [b, ā]]` of `x`, with `a = x₀ + i x₁`, `b = x₂ + i x₃`. -/
def A (x : E4) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨x 0, x 1⟩, ⟨-x 2, x 3⟩; ⟨x 2, x 3⟩, ⟨x 0, -x 1⟩]

theorem inner4 (x y : E4) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  simp [PiLp.inner_apply, Fin.sum_univ_four]
  ring

theorem norm4 (x : E4) (hx : ‖x‖ = 1) : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq x
  rw [hx, Fin.sum_univ_four] at h
  linarith

theorem A_herm (x y : E4) :
    (A x).conjTranspose * A y + ((A x).conjTranspose * A y).conjTranspose
      = (2 * ((inner ℝ x y : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [inner4]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;>
    refine ⟨?_, ?_⟩ <;> ring1

theorem A_trace (x y : E4) :
    Matrix.trace ((A x).conjTranspose * A y) = 2 * ((inner ℝ x y : ℝ) : ℂ) := by
  rw [inner4, Matrix.trace_fin_two]
  simp [A, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff]
  refine ⟨?_, ?_⟩ <;> ring1

theorem A_det (x : E4) (hx : ‖x‖ = 1) : (A x).det = 1 := by
  have h := norm4 x hx
  rw [A, Matrix.det_fin_two_of]
  apply Complex.ext
  · simp
    nlinarith [h]
  · simp
    ring

theorem A_det2 (x y : E4) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ((A x).conjTranspose * A y).det = 1 := by
  rw [Matrix.det_mul, Matrix.det_conjTranspose, A_det x hx, A_det y hy, star_one, one_mul]

end D4Packing.KernelPSD
