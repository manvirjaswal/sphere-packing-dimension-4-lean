/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Positivity.Zonal.Tensor
import D4Packing.Positivity.Zonal.Quat
import D4Packing.Positivity.Zonal.Char

/-!
# Lemma 4.1 (a) for scalar coefficients: positivity of the zonal kernels on `S³`

For unit vectors `x₁, …, x_n` of `ℝ⁴`, real numbers `c_i` and `k ≥ 0`,
`Σ_{i,j} c_i c_j U_k(⟨x_i, x_j⟩) ≥ 0` (`zonal`); as `Z_k = U_k/(k + 1)`, this is Lemma 4.1 (a) for
`1 × 1` matrices. The paper uses the addition formula; here, with `X = Σ_j c_j tp k (A x_j)`, the
sum is `tr((X S_k)ᴴ (X S_k))/(k!)²`, by `trace_kernel`.
-/

namespace D4Packing.KernelPSD
open Finset

theorem trace_conjTranspose_mul_self_re_nonneg {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) :
    0 ≤ (Matrix.trace (M.conjTranspose * M)).re := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun r _ => ?_
  have e : (star (M r s) * M r s).re = (M r s).re * (M r s).re + (M r s).im * (M r s).im := by
    simp [Complex.mul_re]
  rw [e]
  nlinarith [mul_self_nonneg (M r s).re, mul_self_nonneg (M r s).im]

/-- The kernel as a trace: for unit vectors `x`, `y`,
`tr(S_k (A x)^{⊗k ᴴ} (A y)^{⊗k}) = k! U_k(⟨x, y⟩)`. -/
theorem trace_kernel (k : ℕ) (x y : E4) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    Matrix.trace (S k * ((tp k (A x)).conjTranspose * tp k (A y)))
      = (k.factorial : ℂ) * ((Uk k (inner ℝ x y) : ℝ) : ℂ) := by
  rw [← tp_conjTranspose, ← tp_mul]
  exact trace_S_tp k _ _ (A_herm x y) (A_trace x y) (A_det2 x y hx hy)

/-- **Lemma 4.1 (a).** Let `x₁, …, x_n` be unit vectors in `ℝ⁴`. Then
`Σ_{i,j} c_i c_j U_k(⟨x_i, x_j⟩) ≥ 0`, the sum running over all ordered pairs, `i = j` included.
(The case of a `1 × 1` matrix `Q`, with `U_k = (k + 1) Z_k` in place of `Z_k`, for every
`k ≥ 0`.) -/
theorem zonal (k n : ℕ) (x : Fin n → E4) (cf : Fin n → ℝ) (hx : ∀ i, ‖x i‖ = 1) :
    0 ≤ ∑ i, ∑ j, cf i * cf j * Uk k (inner ℝ (x i) (x j)) := by
  obtain ⟨X, hX⟩ : ∃ X : Matrix (W k) (W k) ℂ, X = ∑ j, (cf j : ℂ) • tp k (A (x j)) := ⟨_, rfl⟩
  have hXH : X.conjTranspose = ∑ i, (cf i : ℂ) • (tp k (A (x i))).conjTranspose := by
    rw [hX, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  have key : Matrix.trace (S k * (X.conjTranspose * X))
      = (k.factorial : ℂ) * ((∑ i, ∑ j, cf i * cf j * Uk k (inner ℝ (x i) (x j)) : ℝ) : ℂ) := by
    have e : S k * (X.conjTranspose * X)
        = ∑ i, ∑ j, ((cf i : ℂ) * (cf j : ℂ)) •
            (S k * ((tp k (A (x i))).conjTranspose * tp k (A (x j)))) := by
      rw [hXH, hX, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [mul_comm]
    rw [e, Matrix.trace_sum]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.trace_smul, trace_kernel k (x i) (x j) (hx i) (hx j), smul_eq_mul]
    ring
  have link : Matrix.trace ((X * S k).conjTranspose * (X * S k))
      = (k.factorial : ℂ) * Matrix.trace (S k * (X.conjTranspose * X)) := by
    rw [Matrix.conjTranspose_mul, S_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, S_mul_S, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
  have pos := trace_conjTranspose_mul_self_re_nonneg (X * S k)
  rw [link, key] at pos
  have hk : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = ∑ i, ∑ j, cf i * cf j * Uk k (inner ℝ (x i) (x j)) := ⟨_, rfl⟩
  rw [← hσ] at pos ⊢
  have e : (k.factorial : ℂ) * ((k.factorial : ℂ) * (σ : ℂ))
      = (((k.factorial : ℝ) * ((k.factorial : ℝ) * σ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, Complex.ofReal_re] at pos
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right pos hk) hk

end D4Packing.KernelPSD
