/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Zonal.Fischer

/-!
# Moments of two quadratic forms

For quadratic forms `f`, `g` in four variables with symmetric matrices `F`, `G` (`Quad`), the
moments `moment f g n = fp(fⁿ/n!, gⁿ/n!)` of the Fischer pairing. The matrices
`auxM f g n = (fp(X_i fⁿ/n!, X_j gⁿ/n!))_{ij}` satisfy
`auxM f g (n+1) = moment f g (n+1) · 1 + GF · auxM f g n` (`aux_linear`) and
`tr (auxM f g n) = (4 + 2n) · moment f g n` (`aux_trace`).
-/
noncomputable section
namespace D4Packing.Zonal
open D4Packing.SliceKernel MvPolynomial Finset
open scoped Matrix

/-- `f` is the quadratic form `xᵗFx/2` of the symmetric matrix `F`. -/
structure Quad (f : P4) (F : Mat) : Prop where
  /-- `F` is symmetric. -/
  symm : Fᵀ = F
  /-- `∂f/∂X_i = Σ_k F_{ik} X_k`. -/
  diff : ∀ i, pderiv i f = ∑ k, C (F i k) * X k
  /-- Euler's identity for a form of degree 2. -/
  euler : ∑ i, X i * pderiv i f = 2 * f

/-- The moment `fp(fⁿ/n!, gⁿ/n!)`. -/
def moment (f g : P4) (n : ℕ) := fp (divided f n) (divided g n)
/-- The matrix `(fp(X_i fⁿ/n!, X_j gⁿ/n!))_{ij}`. -/
def auxM (f g : P4) (n : ℕ) : Mat :=
  Matrix.of fun i j => fp (X i * divided f n) (X j * divided g n)

@[simp] theorem moment_zero (f g : P4) : moment f g 0 = 1 := by simp [moment]

theorem aux_entry (i j : I4) (f g : P4) :
    fp (X i * f) (X j * g) = (if i = j then fp f g else 0) +
      fp (pderiv j f) (pderiv i g) := by
  rw [X_fp, pderiv_mul, pderiv_X, Pi.single_apply, fp_add, fp_X]
  by_cases e : i = j <;> simp [e, eq_comm]

@[simp] theorem aux_zero (f g : P4) : auxM f g 0 = 1 := by
  ext i j
  rw [auxM, Matrix.of_apply, aux_entry]
  simp [Matrix.one_apply]

variable {f g : P4} {F G : Mat}

theorem Quad.diff_succ (h : Quad f F) (n : ℕ) (i : I4) :
    pderiv i (divided f (n+1)) = ∑ k, C (F i k) * (X k * divided f n) := by
  rw [diff_divided, h.diff, Finset.sum_mul]
  simp only [mul_assoc]

theorem aux_step (hf : Quad f F) (hg : Quad g G) (n : ℕ) :
    auxM f g (n+1) = moment f g (n+1) • (1 : Mat) + G * (auxM f g n)ᵀ * F := by
  ext i j
  change fp _ _ = _
  rw [aux_entry, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, hf.diff_succ, hg.diff_succ]
  congr 1
  · split <;> simp [moment]
  · rw [sum_fp]
    simp only [fp_sum, C_fp, fp_C, Matrix.mul_apply, Finset.sum_mul,
      Matrix.transpose_apply, auxM, Matrix.of_apply]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro l _
    have h : F k j = F j k := congrArg (fun M : Mat => M j k) hf.symm
    rw [h]
    ring

theorem aux_linear (hf : Quad f F) (hg : Quad g G) (n : ℕ) :
    auxM f g (n+1) = moment f g (n+1) • (1 : Mat) + (G * F) * auxM f g n := by
  have h : ∀ k, (auxM f g k)ᵀ * F = F * auxM f g k ∧
      G * (auxM f g k)ᵀ = auxM f g k * G := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [aux_step hf hg, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
          Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hf.symm,
          hg.symm]
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
      constructor
      · rw [← ih.2]
        simp only [mul_assoc]
      · rw [mul_assoc G _ F, ih.1]
        simp only [mul_assoc]
  rw [aux_step hf hg, mul_assoc G _ F, (h n).1, mul_assoc]

theorem Quad.euler_divided (h : Quad f F) (n : ℕ) :
    (∑ i, X i * pderiv i (divided f n)) = C (2 * (n:ℂ)) * divided f n := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [diff_divided, ← mul_assoc, ← Finset.sum_mul, h.euler]
    have e : (↑n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have e' : (2 * (↑n + 1 : ℂ)) * (((↑n + 1 : ℂ) * n.factorial)⁻¹) =
        2 * (n.factorial : ℂ)⁻¹ := by rw [mul_inv_rev]; field_simp
    unfold divided
    rw [← mul_assoc (C _), ← map_mul, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_succ, e', map_mul, map_ofNat, pow_succ]
    ring

theorem aux_trace (hg : Quad g G) (f : P4) (n : ℕ) :
    (auxM f g n).trace = (4 + 2 * (n : ℂ)) * moment f g n := by
  have hh := congrArg (fp (divided f n)) (hg.euler_divided n)
  rw [fp_sum, fp_C] at hh
  simp only [fp_X] at hh
  simp only [Matrix.trace, Matrix.diag_apply, auxM, Matrix.of_apply, aux_entry, ↓reduceIte,
    sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hh, moment]
  push_cast
  ring

end D4Packing.Zonal
