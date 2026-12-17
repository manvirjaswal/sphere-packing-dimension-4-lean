/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib.Analysis.InnerProductSpace.NormDet
import D4Packing.Lattice.D4

/-!
# Covering radius and orientation of `√2 D₄`

Two facts used in Section 7. Every point of `ℝ⁴` is within distance `1` of `D₄` (`parity_round`),
so within `√2` of `√2 D₄` (`d4_cover`). And `√2 D₄` is preserved by a reflection, so an
orthogonal image of it is also its image under a rotation (`orient`).
-/

noncomputable section

namespace D4Packing.ContactPropagation

open D4Packing.PackingBounds Real Submodule
open scoped InnerProductSpace

/-- Every point of `ℝ⁴` is within distance `1` of `D₄`, as in the proof of Corollary 1.3: round
each coordinate to a nearest integer, and if the sum is odd, move a coordinate with the largest
rounding error to its other neighbor. -/
theorem parity_round (v : Fin 4 → ℝ) :
    ∃ n : Fin 4 → ℤ, (2 : ℤ) ∣ ∑ j, n j ∧ ∑ j, (v j - n j) ^ 2 ≤ 1 := by
  let m (j : Fin 4) := round (v j)
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => |v j - m j|) Finset.univ_nonempty
  let a := |v i - m i|
  have ha : a ≤ 1 / 2 := abs_sub_round _
  have ha0 : 0 ≤ a := abs_nonneg _
  have herr (j : Fin 4) : (v j - m j) ^ 2 ≤ a ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hi j (Finset.mem_univ _)) 2
  let d : ℤ := if 2 ∣ ∑ j, m j then 0 else if (m i : ℝ) ≤ v i then 1 else -1
  let n (j : Fin 4) := m j + if j = i then d else 0
  refine ⟨n, ?_, ?_⟩
  · simp only [n, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    unfold d
    split_ifs <;> omega
  have one : (v i - n i) ^ 2 ≤ a ^ 2 + (1 - 2 * a) := by
    simp only [n, ite_true, Int.cast_add, d]
    split_ifs with hp hs
    · simpa using (herr i).trans (show a ^ 2 ≤ a ^ 2 + (1 - 2 * a) by linarith)
    · unfold a
      rw [abs_of_nonneg (sub_nonneg.mpr hs)]
      push_cast
      exact le_of_eq (by ring)
    · unfold a
      rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hs))]
      push_cast
      exact le_of_eq (by ring)
  calc
    _ ≤ ∑ j : Fin 4, (a ^ 2 + if j = i then 1 - 2 * a else 0) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases h : j = i
      · subst j
        simpa using one
      · simpa [n, h] using herr j
    _ = 4 * a ^ 2 + (1 - 2 * a) := by simp [Finset.sum_add_distrib]
    _ ≤ 1 := by nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha)]

/-- The point `√2 n` of `E4` for an integer vector `n`. -/
def scaled (n : Fin 4 → ℤ) : E4 := WithLp.toLp 2 (fun i => √2 * n i)

private theorem mem_scaled {x : E4} :
    x ∈ D4set ↔ ∃ n : Fin 4 → ℤ, (2 : ℤ) ∣ ∑ i, n i ∧ x = scaled n := by
  simp only [D4set, Set.mem_ofPred_eq, Submodule.evenLattice, Submodule.mem_map,
    mem_evenLatticeInt]
  constructor
  · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
    exact ⟨n, hn, rfl⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨_, ⟨n, hn, rfl⟩, rfl⟩

/-- Every point of `ℝ⁴` is within distance `√2` of `√2 D₄`. -/
theorem d4_cover (x : E4) : ∃ y ∈ D4set, dist x y ≤ √2 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : √2 ≠ 0 := by positivity
  obtain ⟨n, hn, h⟩ := parity_round (fun i => x i / √2)
  refine ⟨scaled n, mem_scaled.mpr ⟨n, hn, rfl⟩, ?_⟩
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  calc
    _ = 2 * ∑ i, (x i / √2 - n i) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.norm_eq_abs, sq_abs]
      change (x i - √2 * n i) ^ 2 = _
      rw [show x i - √2 * n i = √2 * (x i / √2 - n i) by field_simp,
        mul_pow, h2]
    _ ≤ 2 := by linarith

/-- The line spanned by the first coordinate vector; the reflection in it fixes coordinate `0` and
negates the other three. -/
private def axis := ℝ ∙ (EuclideanSpace.single (0 : Fin 4) (1 : ℝ) : E4)

private theorem reflect_mem {x : E4} (hx : x ∈ D4set) : axis.reflection x ∈ D4set := by
  obtain ⟨n, hn, rfl⟩ := mem_scaled.mp hx
  apply mem_scaled.mpr
  refine ⟨fun j => (if j = 0 then 2 * n 0 else 0) - n j, ?_, ?_⟩
  · simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact dvd_sub (dvd_mul_right _ _) hn
  · unfold axis
    rw [Submodule.reflection_singleton_apply, EuclideanSpace.inner_single_left]
    ext j
    by_cases h : j = 0
    · subst j
      simp [scaled, two_smul]
      ring
    · simp [scaled, two_smul, h]

private theorem det_axis :
    LinearMap.det axis.reflection.toLinearEquiv.toLinearMap = -1 := by
  have he : (EuclideanSpace.single (0 : Fin 4) (1 : ℝ) : E4) ≠ 0 := by simp
  have hd : Module.finrank ℝ axis = 1 := finrank_span_singleton he
  have h := axis.finrank_add_finrank_orthogonal
  rw [hd, finrank_euclideanSpace, Fintype.card_fin] at h
  rw [Submodule.det_reflection, show Module.finrank ℝ axisᗮ = 3 by omega]
  norm_num

/-- The remark of Section 7 that `S` may be taken to be a rotation: every orthogonal image of
`√2 D₄` is its image under a linear isometry of determinant `1`. -/
theorem orient (T : E4 ≃ₗᵢ[ℝ] E4) :
    ∃ S : E4 ≃ₗᵢ[ℝ] E4, LinearMap.det S.toLinearEquiv.toLinearMap = 1 ∧
      T '' D4set = S '' D4set := by
  have habs : |LinearMap.det T.toLinearEquiv.toLinearMap| = 1 := by
    rw [← LinearMap.normDet_eq_abs_det]
    exact T.toLinearIsometry.normDet_eq_one
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp habs with h | h
  · exact ⟨T, h, rfl⟩
  refine ⟨axis.reflection.trans T, ?_, Set.Subset.antisymm ?_ ?_⟩
  · change LinearMap.det (T.toLinearEquiv.toLinearMap.comp
      axis.reflection.toLinearEquiv.toLinearMap) = 1
    rw [LinearMap.det_comp, h, det_axis]
    norm_num
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨axis.reflection x, reflect_mem hx, by
      rw [LinearIsometryEquiv.trans_apply, Submodule.reflection_reflection]⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨axis.reflection x, reflect_mem hx, rfl⟩

end D4Packing.ContactPropagation
