/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs

/-!
# The volume of the order simplex

The order simplex `{x ∈ [0,1]ⁿ : x₀ ≤ x₁ ≤ … ≤ x_{n−1}}` has volume `1/n!`, because its `n!` images
under the permutations of the coordinates cover the unit cube and meet pairwise in null sets. This
is the base case of the volume of a simplex (`volume_simplex`), used for the volume `Ξ` of a flag in
Lemma 2.3.
-/

namespace D4Packing.Voronoi

open MeasureTheory Set Function
open scoped ENNReal

/-- The order simplex `{x ∈ [0,1]ⁿ : x₀ ≤ x₁ ≤ … ≤ x_{n−1}}`. -/
def orderSimplex (n : ℕ) : Set (Fin n → ℝ) := {x | Monotone x} ∩ Icc 0 1

theorem isClosed_orderSimplex (n : ℕ) : IsClosed (orderSimplex n) := by
  have h : {x : Fin n → ℝ | Monotone x} = ⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {x | x i ≤ x j} := by
    ext x
    simp [Monotone]
  unfold orderSimplex
  rw [h]
  refine IsClosed.inter ?_ isClosed_Icc
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le (continuous_apply i) (continuous_apply j)

theorem volume_setOf_apply_eq {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    volume {x : Fin n → ℝ | x i = x j} = 0 := by
  let f : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj j
  have h : {x : Fin n → ℝ | x i = x j} = (LinearMap.ker f : Set (Fin n → ℝ)) := by
    ext x
    simp [f, sub_eq_zero]
  rw [h]
  refine Measure.addHaar_submodule volume _ fun htop => ?_
  have hmem : (Pi.single i 1 : Fin n → ℝ) ∈ LinearMap.ker f := by rw [htop]; trivial
  have : f (Pi.single i 1) = 0 := hmem
  simp [f, Pi.single_eq_of_ne' hij] at this

theorem volume_orderSimplex (n : ℕ) : volume (orderSimplex n) = (n.factorial : ℝ≥0∞)⁻¹ := by
  let S : Equiv.Perm (Fin n) → Set (Fin n → ℝ) := fun σ => (fun x => x ∘ σ) ⁻¹' orderSimplex n
  have hmeas : ∀ σ, MeasurableSet (S σ) := fun σ =>
    ((isClosed_orderSimplex n).preimage (by fun_prop)).measurableSet
  -- the images cover the cube
  have hcover : ⋃ σ, S σ = Icc (0 : Fin n → ℝ) 1 := by
    ext x
    simp only [mem_iUnion, S, mem_preimage, orderSimplex, mem_inter_iff, mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨σ, -, h0, h1⟩
      refine ⟨fun i => ?_, fun i => ?_⟩
      · simpa using h0 (σ.symm i)
      · simpa using h1 (σ.symm i)
    · rintro ⟨h0, h1⟩
      exact ⟨Tuple.sort x, Tuple.monotone_sort x, fun i => h0 (Tuple.sort x i), fun i =>
          h1 (Tuple.sort x i)⟩
  -- each image has the volume of the simplex
  have hvol : ∀ σ, volume (S σ) = volume (orderSimplex n) := fun σ =>
    ((volume_measurePreserving_piCongrLeft (fun _ => ℝ) σ).symm).measure_preimage
      (isClosed_orderSimplex n).measurableSet.nullMeasurableSet
  -- two images meet in a null set
  have hdisj : Pairwise (AEDisjoint volume on S) := by
    intro σ τ hστ
    have hsub : S σ ∩ S τ ⊆ ⋃ i, ⋃ j, ⋃ (_ : i ≠ j), {x : Fin n → ℝ | x i = x j} := by
      rintro x ⟨⟨hσ, -⟩, ⟨hτ, -⟩⟩
      by_contra hx
      apply hστ
      have hinj : Function.Injective x := by
        intro i j hij
        by_contra hne
        exact hx (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hne, hij⟩⟩⟩)
      have := Tuple.unique_monotone hσ hτ
      ext i
      exact congrArg Fin.val (hinj (congrFun this i))
    refine measure_mono_null hsub ?_
    refine measure_iUnion_null fun i =>
      measure_iUnion_null fun j => measure_iUnion_null fun hij => ?_
    exact volume_setOf_apply_eq hij
  have hcube : volume (Icc (0 : Fin n → ℝ) 1) = 1 := by
    rw [Real.volume_Icc_pi]
    simp
  have hsum : (n.factorial : ℝ≥0∞) * volume (orderSimplex n) = 1 := by
    rw [← hcube, ← hcover, measure_iUnion₀ hdisj fun σ => (hmeas σ).nullMeasurableSet,
      tsum_fintype, Finset.sum_congr rfl fun σ _ => hvol σ, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm] at hsum)

end D4Packing.Voronoi
