/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Voronoi.Split

/-!
# Volumes from a profile, for Lemma 2.3 with two and three sites

Two measure-theoretic tools for the densities of Lemma 2.3 when `k ≤ 2`, with no hypothesis. A set
`T ⊆ ℝ⁴` whose points `a + w` (`a ∈ D`, `0 ≠ w ∈ D^⊥`) are described by a profile `P ⊆ D × ℝ` in
`|w|` and a set `s` of directions `w/|w|` has volume `toSphere(s) ∫_D ∫_{r > 0} 1_P(a, r) r^{m−1}`,
where `m` is the dimension of `D^⊥`, whatever `T ∩ D` is. And `apexMeas x Γ` is the measure
`toSphere` of `Γ` on the unit sphere of the orthogonal complement of the span of the sites
(Mathlib's `Measure.toSphere_apply'`).
-/

namespace D4Packing.Voronoi

open MeasureTheory Metric Set Real D4Packing.CellBounds D4Packing.PackingBounds
open scoped Pointwise

noncomputable section

variable (D : Submodule ℝ E4)

/-- The volume of a set `T` described over a subspace `D` by a profile `P` in the distance to `D`
and a set `s` of directions in `D^⊥`. -/
theorem volume_of_profile [Nontrivial Dᗮ] {T : Set E4} {s : Set Dᗮ} (hs : MeasurableSet s)
    {P : Set (D × ℝ)} (hP : MeasurableSet P)
    (hT : ∀ (a : D) (w : Dᗮ), w ≠ 0 →
      ((a : E4) + (w : E4) ∈ T ↔ (a, ‖w‖) ∈ P ∧ ‖w‖⁻¹ • w ∈ s)) :
    volume T = (volume : Measure Dᗮ).toSphere {e | (e : Dᗮ) ∈ s} *
      ∫⁻ a, (∫⁻ r in {r : ℝ | 0 < r ∧ (a, r) ∈ P},
        ENNReal.ofReal (r ^ (Module.finrank ℝ Dᗮ - 1))) := by
  rw [← (measurePreserving_splitE D).measure_preimage_equiv, ← measure_polarSet volume hs hP]
  have h1 : polarSet s P ⊆ splitE D ⁻¹' T := by
    rintro ⟨a, w⟩ ⟨hw, hP', hs'⟩
    rw [mem_preimage, splitE_apply]
    exact (hT a w hw).2 ⟨hP', hs'⟩
  have h2 : splitE D ⁻¹' T ⊆ polarSet s P ∪ (univ ×ˢ {0}) := by
    rintro ⟨a, w⟩ h
    by_cases hw : w = 0
    · exact Or.inr ⟨mem_univ _, hw⟩
    · rw [mem_preimage, splitE_apply] at h
      exact Or.inl ⟨hw, ((hT a w hw).1 h).1, ((hT a w hw).1 h).2⟩
  have h0 : (volume : Measure (D × Dᗮ)) (univ ×ˢ {0}) = 0 := by
    rw [show (volume : Measure (D × Dᗮ)) = (volume : Measure D).prod volume from rfl,
      Measure.prod_prod, measure_singleton, mul_zero]
  refine le_antisymm ?_ (measure_mono h1)
  calc volume (splitE D ⁻¹' T) ≤ volume (polarSet s P ∪ (univ ×ˢ {0})) := measure_mono h2
    _ ≤ volume (polarSet s P) + volume (univ ×ˢ ({0} : Set Dᗮ)) := measure_union_le _ _
    _ = _ := by rw [h0, add_zero]; rfl

variable {k : ℕ} (x : Fin (k + 1) → E4)

/-- The measure `apexMeas x Γ` of a set of apex directions is its measure `toSphere` on the unit
sphere of the orthogonal complement of the span of the sites. -/
theorem apexMeas_eq_toSphere (hk : k ≤ 4) {Γ : Set E4} (hΓm : MeasurableSet Γ)
    (hΓ : ∀ e ∈ Γ, IsApexDir x e)
    (hdim : Module.finrank ℝ ((affineSpan ℝ (range x)).direction)ᗮ = 4 - k) :
    apexMeas x Γ = (volume : Measure ((affineSpan ℝ (range x)).direction)ᗮ).toSphere.real
      {e | (((e : ((affineSpan ℝ (range x)).direction)ᗮ)) : E4) ∈ Γ} := by
  set D := (affineSpan ℝ (range x)).direction with hD
  have hs : MeasurableSet {e : sphere (0 : Dᗮ) 1 | ((e : Dᗮ) : E4) ∈ Γ} :=
    hΓm.preimage (measurable_subtype_coe.comp measurable_subtype_coe)
  have hset : (Ioo (0 : ℝ) 1 •
      ((Subtype.val : sphere (0 : Dᗮ) 1 → Dᗮ) ''
      {e : sphere (0 : Dᗮ) 1 | ((e : Dᗮ) : E4) ∈ Γ}) : Set Dᗮ) =
      {w : Dᗮ | ∃ e ∈ Γ, ∃ t ∈ Ioo (0 : ℝ) 1, (w : E4) = t • e} := by
    ext w
    simp only [Set.mem_smul, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht, _, ⟨e, he, rfl⟩, rfl⟩
      exact ⟨_, he, t, ht, rfl⟩
    · rintro ⟨e, he, t, ht, hw⟩
      have me : e ∈ Dᗮ := (Submodule.mem_orthogonal' D e).2 fun v hv => (hΓ e he).2 v hv
      refine ⟨t, ht, ⟨e, me⟩, ⟨⟨⟨e, me⟩, ?_⟩, he, rfl⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm]
        exact (hΓ e he).1
      · ext
        rw [hw]
        rfl
  unfold apexMeas
  rw [measureReal_def, measureReal_def, Measure.toSphere_apply' _ hs, hset, ENNReal.toReal_mul,
      hdim,
    ENNReal.toReal_natCast, Nat.cast_sub hk]
  rfl

end

end D4Packing.Voronoi
