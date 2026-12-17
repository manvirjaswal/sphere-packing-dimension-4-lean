/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

/-!
# Cones of directions

The fractions `Ω` and `Θ` of Section 2.3 are fractions of directions along which rays enter a set.
For a set `K` of a finite-dimensional real normed space that is star-shaped about `0` (with `v ∈ K`
every `θ • v`, `0 < θ ≤ 1`, lies in `K`), the cone `{u | ∃ t > 0, t • u ∈ K}` of these directions is
the union of the dilates `(n + 1) • K`. Hence two such cones meet inside the cone of the
intersection, a Haar-null star-shaped set has a null cone, and a measurable one a measurable cone.
Also: the convex hull of a finite family is the image of the standard simplex, and a union over a
compact set of parameters of convex hulls of continuously varying finite families is compact.
-/

namespace D4Packing.Voronoi

open MeasureTheory Set Pointwise

section Cone

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `K` is star-shaped about `0` along half-open segments. -/
def Star0 (K : Set F) : Prop := ∀ v ∈ K, ∀ θ : ℝ, 0 < θ → θ ≤ 1 → θ • v ∈ K

/-- The directions `u` along which the ray `t ↦ t • u` (`t > 0`) enters `K`. -/
def cone0 (K : Set F) : Set F := {u | ∃ t : ℝ, 0 < t ∧ t • u ∈ K}

theorem Star0.inter {K K' : Set F} (h : Star0 K) (h' : Star0 K') : Star0 (K ∩ K') :=
  fun v hv θ h0 h1 => ⟨h v hv.1 θ h0 h1, h' v hv.2 θ h0 h1⟩

theorem cone0_inter_subset {K K' : Set F} (h : Star0 K) (h' : Star0 K') :
    cone0 K ∩ cone0 K' ⊆ cone0 (K ∩ K') := by
  rintro u ⟨⟨t, ht, hu⟩, ⟨t', ht', hu'⟩⟩
  have hm : 0 < min t t' := lt_min ht ht'
  refine ⟨min t t', hm, ?_, ?_⟩
  · have e : min t t' • u = (min t t' / t) • (t • u) := by
      rw [smul_smul, div_mul_cancel₀ _ ht.ne']
    rw [e]
    exact h _ hu _ (div_pos hm ht) ((div_le_one ht).2 (min_le_left _ _))
  · have e : min t t' • u = (min t t' / t') • (t' • u) := by
      rw [smul_smul, div_mul_cancel₀ _ ht'.ne']
    rw [e]
    exact h' _ hu' _ (div_pos hm ht') ((div_le_one ht').2 (min_le_right _ _))

theorem cone0_eq_iUnion {K : Set F} (h : Star0 K) :
    cone0 K = ⋃ n : ℕ, ((n : ℝ) + 1) • K := by
  ext u
  simp only [cone0, mem_ofPred_eq, mem_iUnion, Set.mem_smul_set]
  constructor
  · rintro ⟨t, ht, hu⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hnt : 1 ≤ ((n : ℝ) + 1) * t := by
      rw [div_lt_iff₀ hn1] at hn
      linarith [mul_comm t ((n : ℝ) + 1)]
    refine ⟨n, (1 / ((n : ℝ) + 1)) • u, ?_, ?_⟩
    · have e : (1 / ((n : ℝ) + 1)) • u = (1 / (((n : ℝ) + 1) * t)) • (t • u) := by
        rw [smul_smul]
        congr 1
        field_simp
      rw [e]
      refine h _ hu _ (by positivity) ?_
      rw [div_le_one (by positivity)]
      exact hnt
    · rw [smul_smul, mul_one_div_cancel hn1.ne', one_smul]
  · rintro ⟨n, v, hv, rfl⟩
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine ⟨1 / ((n : ℝ) + 1), by positivity, ?_⟩
    rw [smul_smul, one_div_mul_cancel hn1.ne', one_smul]
    exact hv

variable [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]

/-- A Haar-null star-shaped set has a null cone of directions. -/
theorem measure_cone0_null (μ : Measure F) [μ.IsAddHaarMeasure] {K : Set F} (h : Star0 K)
    (h0 : μ K = 0) : μ (cone0 K) = 0 := by
  rw [cone0_eq_iUnion h]
  refine measure_iUnion_null fun n => ?_
  rw [Measure.addHaar_smul, h0, mul_zero]

/-- Two cones of star-shaped sets whose intersection is null meet in a null set. -/
theorem measure_cone0_inter_null (μ : Measure F) [μ.IsAddHaarMeasure] {K K' : Set F}
    (h : Star0 K) (h' : Star0 K') (h0 : μ (K ∩ K') = 0) : μ (cone0 K ∩ cone0 K') = 0 :=
  measure_mono_null (cone0_inter_subset h h') (measure_cone0_null μ (h.inter h') h0)

omit [FiniteDimensional ℝ F] in
theorem measurableSet_cone0 {K : Set F} (h : Star0 K) (hm : MeasurableSet K) :
    MeasurableSet (cone0 K) := by
  rw [cone0_eq_iUnion h]
  exact MeasurableSet.iUnion fun n =>
    hm.const_smul_of_ne_zero (by positivity : ((n : ℝ) + 1) ≠ 0)

end Cone

section Hull

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The nonnegative weights of total mass one for a family of `n` points. -/
def simplexWeights (n : ℕ) : Set (Fin n → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

private theorem convex_simplexWeights (n : ℕ) : Convex ℝ (simplexWeights n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp_rw [Pi.add_apply, Pi.smul_apply]
    rwa [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum,
      hx.2, hy.2, smul_eq_mul, smul_eq_mul, mul_one, mul_one]

private theorem isCompact_simplexWeights (n : ℕ) : IsCompact (simplexWeights n) := by
  have h : simplexWeights n =
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) => (t.weights : Fin n → ℝ)) := by
    rw [Convexity.StdSimplex.range_toFun_comp_weights]
    ext w
    simp only [simplexWeights, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [h, ← Set.image_univ]
  exact isCompact_univ.image (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin n)).continuous

/-- The convex hull of a finite family is the image of the standard simplex. -/
theorem convexHull_range_eq_image {n : ℕ} (f : Fin n → F) :
    convexHull ℝ (range f) = (fun w : Fin n → ℝ => ∑ i, w i • f i) '' simplexWeights n := by
  apply Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨i, rfl⟩
      have hw : Pi.single i (1 : ℝ) ∈ simplexWeights n :=
        ⟨fun j => by by_cases h : j = i <;> simp [h], by simp⟩
      refine ⟨Pi.single i 1, hw, ?_⟩
      simp [Pi.single_apply]
    · have hl : IsLinearMap ℝ (fun w : Fin n → ℝ => ∑ i, w i • f i) :=
        ⟨fun a b => by simp [add_smul, Finset.sum_add_distrib],
          fun c a => by simp [smul_smul, Finset.smul_sum]⟩
      exact (convex_simplexWeights n).is_linear_image hl
  · rintro _ ⟨w, hw, rfl⟩
    exact mem_convexHull_of_exists_fintype w f hw.1 hw.2 (fun i => mem_range_self i) rfl

/-- A union, over a compact set of parameters, of the convex hulls of a continuously varying finite
family, is compact. -/
theorem isCompact_iUnion_convexHull {T : Type*} [TopologicalSpace T] {n : ℕ} {S : Set T}
    (hS : IsCompact S) (v : T → Fin n → F) (hv : Continuous v) :
    IsCompact (⋃ e ∈ S, convexHull ℝ (range (v e))) := by
  have e : (⋃ e ∈ S, convexHull ℝ (range (v e))) =
      (fun z : T × (Fin n → ℝ) => ∑ i, z.2 i • v z.1 i) '' (S ×ˢ simplexWeights n) := by
    ext y
    simp only [mem_iUnion₂, convexHull_range_eq_image, mem_image, mem_prod, Prod.exists]
    constructor
    · rintro ⟨e, he, w, hw, rfl⟩
      exact ⟨e, w, ⟨he, hw⟩, rfl⟩
    · rintro ⟨e, w, ⟨he, hw⟩, rfl⟩
      exact ⟨e, he, w, hw, rfl⟩
  rw [e]
  refine (hS.prod (isCompact_simplexWeights n)).image ?_
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_snd).smul ((continuous_apply i).comp
        (hv.comp continuous_fst))

end Hull

end D4Packing.Voronoi
