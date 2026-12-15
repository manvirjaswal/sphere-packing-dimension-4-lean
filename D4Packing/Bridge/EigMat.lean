/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib
import D4Packing.Bridge.Eig

/-!
# The eigenvalue bound for `𝒟`, in matrix form

For a real symmetric `n × n` matrix `A` with eigenvalues `μ_0 ≥ … ≥ μ_{n−1}` and every positive
semidefinite `G′` of rank at most `r`, `‖G′ − A‖_F² ≥ Σ_{l<r} min{μ_l, 0}² + Σ_{l≥r} μ_l²`
(`dist_psd_rank_ge`). Section D.4, method (ii), states the equality for the minimum over `G′`, with
`r = 4` and `n = 12`; only this lower bound is used.
-/

namespace D4Packing.Bridge
open Finset Module
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem sum_norm_sq_basis {ι κ : Type*} [Fintype ι] [Fintype κ] {S : E →ₗ[ℝ] E} (hS : S.IsSymmetric)
    (b : OrthonormalBasis ι ℝ E) (e : OrthonormalBasis κ ℝ E) :
    ∑ l, ‖S (b l)‖ ^ 2 = ∑ j, ‖S (e j)‖ ^ 2 := by
  have h1 : ∀ l, ‖S (b l)‖ ^ 2 = ∑ j, inner ℝ (S (e j)) (b l) * inner ℝ (b l) (S (e j)) := by
    intro l
    rw [← real_inner_self_eq_norm_sq, ← e.sum_inner_mul_inner (S (b l)) (S (b l))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hS (b l) (e j), ← hS (e j) (b l)]
    ring
  have h2 : ∀ j, ‖S (e j)‖ ^ 2 = ∑ l, inner ℝ (S (e j)) (b l) * inner ℝ (b l) (S (e j)) := by
    intro j
    rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner (S (e j)) (S (e j))]
  rw [Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_congr rfl fun j _ => h2 j]
  exact Finset.sum_comm

theorem sum_sq_eig_eq {n : ℕ} {κ : Type*} [Fintype κ] {S : E →ₗ[ℝ] E} (hS : S.IsSymmetric)
    (hn : finrank ℝ E = n) (e : OrthonormalBasis κ ℝ E) :
    ∑ l ∈ Finset.range n, (eigN hS hn l) ^ 2 = ∑ j, ‖S (e j)‖ ^ 2 := by
  rw [← sum_norm_sq_basis hS (hS.eigenvectorBasis hn) e, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [apply_eb hS hn l, norm_smul, (hS.eigenvectorBasis hn).orthonormal.1 l, mul_one,
    Real.norm_eq_abs, sq_abs]
  unfold eigN
  rw [dif_pos l.2]

variable {n : ℕ}

/-- The sorted eigenvalues `μ_0 ≥ μ_1 ≥ …` (with multiplicity) of a real symmetric matrix, as a
sequence (`0` from the index `n` on): Mathlib's `LinearMap.IsSymmetric.eigenvalues` of the operator
of `A`. -/
def eigM (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (l : ℕ) : ℝ :=
  eigN (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA) finrank_euclideanSpace_fin l

theorem toEuclideanLin_basisFun (N : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (Matrix.toEuclideanLin N (EuclideanSpace.basisFun (Fin n) ℝ j)) i = N i j := by
  rw [EuclideanSpace.basisFun_apply, Matrix.toLpLin_apply]
  simp [Matrix.mulVec_single_one]

theorem sum_sq_eigM (N : Matrix (Fin n) (Fin n) ℝ) (hN : N.IsHermitian) :
    ∑ l ∈ Finset.range n, (eigM N hN l) ^ 2 = ∑ i, ∑ j, (N i j) ^ 2 := by
  unfold eigM
  rw [sum_sq_eig_eq _ _ (EuclideanSpace.basisFun (Fin n) ℝ), Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← real_inner_self_eq_norm_sq,
    ← (EuclideanSpace.basisFun (Fin n) ℝ).sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.basisFun_inner, EuclideanSpace.inner_basisFun_real, toEuclideanLin_basisFun]
  ring

/-- The eigenvalue bound for `𝒟` (Section D.4, method (ii)): for a real symmetric `A` with
eigenvalues `μ_0 ≥ μ_1 ≥ …` and every positive semidefinite `G` of rank at most `r ≤ n`,
`Σ_{l<r} min{μ_l, 0}² + Σ_{r≤l<n} μ_l² ≤ ‖A − G‖_F²`. -/
theorem dist_psd_rank_ge (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosSemidef) (r : ℕ) (hr : r ≤ n) (hrank : G.rank ≤ r) :
    ∑ l ∈ Finset.range r, (min (eigM A hA l) 0) ^ 2 + ∑ l ∈ Finset.Ico r n, (eigM A hA l) ^ 2
      ≤ ∑ i, ∑ j, (A i j - G i j) ^ 2 := by
  have hN : (A - G).IsHermitian := hA.sub hG.isHermitian
  have h := sum_sq_eig_ge (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hN) finrank_euclideanSpace_fin
    (Matrix.toEuclideanLin G) ?_ ?_ r hr ?_
  · have e := sum_sq_eigM (A - G) hN
    unfold eigM at e ⊢
    rw [e] at h
    simpa using h
  · intro x
    have h0 := hG.dotProduct_mulVec_nonneg (WithLp.ofLp x)
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply]
    simpa [dotProduct_comm] using h0
  · intro x
    rw [map_sub, LinearMap.sub_apply]
  · have h1 := (Matrix.toEuclideanLin G).finrank_range_add_finrank_ker
    rw [finrank_euclideanSpace_fin] at h1
    have h2 : G.rank = finrank ℝ (LinearMap.range (Matrix.toEuclideanLin G)) :=
      Matrix.rank_eq_finrank_range_toLin G (PiLp.basisFun 2 ℝ (Fin n)) (PiLp.basisFun 2 ℝ (Fin n))
    omega

end

end D4Packing.Bridge
