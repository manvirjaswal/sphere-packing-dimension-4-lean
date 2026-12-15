/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib

/-!
# Facts on coefficients and matrices used by the checks of the certificates

* `abs_aeval_le`: on the box `|x_i| ≤ 1`, `|P(x)|` is at most the sum of the absolute values of the
  coefficients of `P` (the residual bounds of Proposition 5.7).
* `quad_ge_dom`: for a symmetric real matrix `D`, `xᵗDx ≥ Σ_i (D_ii − Σ_{j≠i} |D_ij|) x_i²`.
* `posDef_of_domTest`: if an integer lower-triangular `U` with nonzero diagonal makes `UMUᵗ`
  strictly diagonally dominant with positive diagonal, then the symmetric rational matrix `M` is
  positive definite (the test of positive definiteness of Proposition 5.7).
* `quad_nonneg_chol`: if `A − κLLᵗ` is weakly diagonally dominant with `κ ≥ 0`, then the quadratic
  form of `A` is nonnegative (the class A identities of Proposition 5.3).
-/

open Finset Matrix

namespace D4Packing.Capture.Files

theorem abs_aeval_le {σ : Type*} (P : MvPolynomial σ ℚ) (x : σ → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    |MvPolynomial.aeval x P| ≤ ∑ d ∈ P.support, |(P.coeff d : ℝ)| := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [abs_mul]
  have h1 : |∏ i ∈ d.support, x i ^ d i| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun i _ => abs_nonneg _)
      (fun i _ => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hx i))
  have h2 : |algebraMap ℚ ℝ (P.coeff d)| = |(P.coeff d : ℝ)| := rfl
  calc |algebraMap ℚ ℝ (P.coeff d)| * |∏ i ∈ d.support, x i ^ d i|
      ≤ |algebraMap ℚ ℝ (P.coeff d)| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = |(P.coeff d : ℝ)| := by rw [mul_one, h2]

/-- The off-diagonal absolute row sum. -/
def offAbs {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [Ring R] [LinearOrder R]
    [IsOrderedRing R] (D : Matrix (ι) (ι) R)
    (i : ι) : R :=
  ∑ j, if j = i then 0 else |D i j|

theorem quad_ge_dom {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Matrix (ι) (ι) ℝ)
    (hs : ∀ i j, D i j = D j i) (x : ι → ℝ) :
    ∑ i, (D i i - offAbs D i) * x i ^ 2 ≤ ∑ i, ∑ j, x i * D i j * x j := by
  have key : ∀ i j,
      (if j = i then D i i * x i ^ 2 else -(|D i j| * x i ^ 2 + |D i j| * x j ^ 2) / 2)
      ≤ x i * D i j * x j := by
    intro i j
    by_cases h : j = i
    · subst h; simp; ring_nf; exact le_refl _
    · rw [if_neg h]
      rcases le_or_gt 0 (D i j) with hd | hd
      · rw [abs_of_nonneg hd]; nlinarith [mul_nonneg hd (sq_nonneg (x i + x j))]
      · rw [abs_of_neg hd]; nlinarith [mul_nonneg (le_of_lt (neg_pos.mpr hd))
          (sq_nonneg (x i - x j))]
  have hsplit : ∀ i j,
      (if j = i then D i i * x i ^ 2 else -(|D i j| * x i ^ 2 + |D i j| * x j ^ 2) / 2) =
      (if j = i then D i i * x i ^ 2 else 0) - ((if j = i then 0 else |D i j| * x i ^ 2) +
        (if j = i then 0 else |D i j| * x j ^ 2)) / 2 := by
    intro i j; split_ifs <;> ring
  have hS : (∑ i, ∑ j, (if j = i then (0 : ℝ) else |D i j| * x j ^ 2)) =
      ∑ i, ∑ j, (if j = i then (0 : ℝ) else |D i j| * x i ^ 2) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j = i
    · subst h; simp
    · rw [if_neg (Ne.symm h), if_neg h, hs j i]
  have hL : ∑ i, (D i i - offAbs D i) * x i ^ 2 = ∑ i, D i i * x i ^ 2 -
      ∑ i, ∑ j, (if j = i then (0 : ℝ) else |D i j| * x i ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold offAbs
    rw [sub_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have hR : ∀ i,
      (∑ j, ((if j = i then D i i * x i ^ 2 else 0) - ((if j = i then 0 else |D i j| * x i ^ 2) +
      (if j = i then 0 else |D i j| * x j ^ 2)) / 2)) = D i i * x i ^ 2 -
      ((∑ j, (if j = i then (0 : ℝ) else |D i j| * x i ^ 2)) + ∑ j,
          (if j = i then (0 : ℝ) else |D i j| * x j ^ 2)) / 2 := by
    intro i
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
    simp
  calc ∑ i, (D i i - offAbs D i) * x i ^ 2
      = ∑ i, ∑ j,
          ((if j = i then D i i * x i ^ 2 else 0) - ((if j = i then 0 else |D i j| * x i ^ 2) +
          (if j = i then 0 else |D i j| * x j ^ 2)) / 2) := by
        rw [Finset.sum_congr rfl (fun i _ => hR i), Finset.sum_sub_distrib, ← Finset.sum_div,
          Finset.sum_add_distrib, hS, hL]
        ring
    _ ≤ ∑ i, ∑ j, x i * D i j * x j := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [← hsplit]; exact key i j

theorem quad_pos_dom {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Matrix (ι) (ι) ℝ)
    (hs : ∀ i j, D i j = D j i)
    (hd : ∀ i, offAbs D i < D i i) (x : ι → ℝ) (hx : x ≠ 0) :
    0 < ∑ i, ∑ j, x i * D i j * x j := by
  refine lt_of_lt_of_le ?_ (quad_ge_dom D hs x)
  obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := by
    by_contra h; push_neg at h; exact hx (funext h)
  refine Finset.sum_pos' (fun i _ => mul_nonneg (sub_nonneg.mpr (hd i).le) (sq_nonneg _))
      ⟨k, mem_univ _, ?_⟩
  exact mul_pos (sub_pos.mpr (hd k)) (by positivity)

theorem quad_nonneg_dom {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Matrix (ι) (ι) ℝ)
    (hs : ∀ i j, D i j = D j i)
    (hd : ∀ i, offAbs D i ≤ D i i) (x : ι → ℝ) : 0 ≤ ∑ i, ∑ j, x i * D i j * x j :=
  le_trans (Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (hd i)) (sq_nonneg _))
      (quad_ge_dom D hs x)

lemma quad_eq_dot {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Matrix (ι) (ι) ℝ) (x : ι → ℝ) :
    star x ⬝ᵥ (D *ᵥ x) = ∑ i, ∑ j, x i * D i j * x j := by
  simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]

lemma posDef_of_dom {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Matrix (ι) (ι) ℝ)
    (hs : ∀ i j, D i j = D j i)
    (hd : ∀ i, offAbs D i < D i i) : D.PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · ext i j; simp [hs j i]
  · rw [quad_eq_dot]; exact quad_pos_dom D hs hd x hx

/-- The test of positive definiteness of Section D.6: an integer lower-triangular matrix `U` with
nonzero diagonal for which `UMUᵗ` is strictly diagonally dominant with positive diagonal. -/
def DomTest {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  ∃ U : Matrix (Fin n) (Fin n) ℤ, (∀ i j, i < j → U i j = 0) ∧ (∀ i, U i i ≠ 0) ∧
    ∀ i, offAbs (U.map (Int.cast : ℤ → ℚ) * M * (U.map (Int.cast : ℤ → ℚ))ᵀ) i <
      (U.map (Int.cast : ℤ → ℚ) * M * (U.map (Int.cast : ℤ → ℚ))ᵀ) i i

lemma offAbs_cast {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix (ι) (ι) ℚ) (i : ι) :
    offAbs (S.map (Rat.cast : ℚ → ℝ)) i = ((offAbs S i : ℚ) : ℝ) := by
  unfold offAbs; push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem posDef_of_domTest {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (hM : ∀ i j, M i j = M j i)
    (h : DomTest M) : (M.map (Rat.cast : ℚ → ℝ)).PosDef := by
  obtain ⟨U, hlow, hdiag, hdom⟩ := h
  set Uq := U.map (Int.cast : ℤ → ℚ)
  set Ur : Matrix (Fin n) (Fin n) ℝ := U.map (Int.cast : ℤ → ℝ)
  set S := Uq * M * Uqᵀ
  have hSr : S.map (Rat.cast : ℚ → ℝ) = Ur * M.map (Rat.cast : ℚ → ℝ) * star Ur := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [S, Uq, Ur, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply]
    push_cast
    rfl
  have hSpd : (S.map (Rat.cast : ℚ → ℝ)).PosDef := by
    refine posDef_of_dom _ (fun i j => ?_) (fun i => ?_)
    · have hMt : Mᵀ = M := by ext a b; exact hM b a
      have hSt : Sᵀ = S := by simp only [S, Matrix.transpose_mul, Matrix.transpose_transpose,
          hMt, Matrix.mul_assoc]
      have h := congrFun (congrFun hSt i) j
      rw [Matrix.transpose_apply] at h
      simp only [Matrix.map_apply, h]
    · simp only [offAbs_cast, Matrix.map_apply]; exact_mod_cast hdom i
  rw [hSr] at hSpd
  have hU : IsUnit Ur := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isLowerTriangular Ur (fun i j hij => by
      simp [Ur, hlow i j hij])]
    refine IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
    simp [Ur, hdiag i]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hU).mp hSpd

/-- The test of nonnegativity of the class A identities: if `A − κLLᵗ` is weakly diagonally dominant
with `κ ≥ 0`, `L` an integer matrix and `A` symmetric, then `xᵗAx ≥ 0` for every real `x`. -/
theorem quad_nonneg_chol {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℚ)
    (hA : ∀ i j, A i j = A j i)
    (L : Matrix ι ι ℤ) (κ : ℚ) (hκ : 0 ≤ κ)
    (hd : ∀ i, offAbs (A - κ • (L.map (Int.cast : ℤ → ℚ) * (L.map (Int.cast : ℤ → ℚ))ᵀ)) i ≤
      (A - κ • (L.map (Int.cast : ℤ → ℚ) * (L.map (Int.cast : ℤ → ℚ))ᵀ)) i i)
    (x : ι → ℝ) : 0 ≤ ∑ i, ∑ j, x i * (A i j : ℝ) * x j := by
  set Lq := L.map (Int.cast : ℤ → ℚ)
  set Dq := A - κ • (Lq * Lqᵀ) with hDq
  set Dr := Dq.map (Rat.cast : ℚ → ℝ)
  have hsD : ∀ i j, Dr i j = Dr j i := by
    intro i j
    simp only [Dr, Dq, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply,
      smul_eq_mul, hA i j]
    congr 3
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hdr : ∀ i, offAbs Dr i ≤ Dr i i := by
    intro i
    rw [offAbs_cast]
    simp only [Dr, Matrix.map_apply]
    exact_mod_cast hd i
  have h1 := quad_nonneg_dom Dr hsD hdr x
  have hAij : ∀ i j, (A i j : ℝ) = Dr i j + (κ : ℝ) * ∑ k, (L i k : ℝ) * (L j k : ℝ) := by
    intro i j
    simp only [Dr, Dq, Lq, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, smul_eq_mul]
    push_cast
    ring
  have h2 : ∑ i, ∑ j, x i * (A i j : ℝ) * x j =
      ∑ i, ∑ j, x i * Dr i j * x j + (κ : ℝ) * ∑ k, (∑ i, x i * (L i k : ℝ)) ^ 2 := by
    simp only [hAij, mul_add, add_mul, Finset.sum_add_distrib]
    congr 1
    calc ∑ i, ∑ j, x i * ((κ : ℝ) * ∑ k, (L i k : ℝ) * (L j k : ℝ)) * x j
        = ∑ i, ∑ j, ∑ k, (κ : ℝ) * (x i * (L i k : ℝ) * (x j * (L j k : ℝ))) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ i, ∑ k, ∑ j, (κ : ℝ) * (x i * (L i k : ℝ) * (x j * (L j k : ℝ))) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, (κ : ℝ) * (x i * (L i k : ℝ) * (x j * (L j k : ℝ))) := Finset.sum_comm
      _ = (κ : ℝ) * ∑ k, (∑ i, x i * (L i k : ℝ)) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
  rw [h2]
  exact add_nonneg h1 (mul_nonneg (by exact_mod_cast hκ) (Finset.sum_nonneg fun k _ => sq_nonneg _))

end D4Packing.Capture.Files
