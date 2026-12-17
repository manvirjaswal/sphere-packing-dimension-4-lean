/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Voronoi.FlagFourSites

/-!
# Splitting `ℝ⁴` along a subspace, and polar coordinates over a measure space

Two measure-theoretic tools for the densities of Lemma 2.3 when `k ≤ 2`, with no hypothesis. For a
subspace `K` of `ℝ⁴`, the map `(a, w) ↦ a + w` from `K × K^⊥` to `ℝ⁴` preserves volume, each factor
carrying the volume of its own inner product. And polar coordinates in a finite-dimensional inner
product space `W` of dimension `m ≥ 1`, fibred over a measure space `V`: for a measurable set `s` of
unit vectors and a measurable profile `P ⊆ V × ℝ`, the set
`{(a, w) : w ≠ 0, (a, |w|) ∈ P, w/|w| ∈ s}` has measure
`toSphere(s) ∫_V ∫_{r > 0} 1_P(a, r) r^{m−1} dr da`.
-/

namespace D4Packing.Voronoi

open MeasureTheory Metric Set Real D4Packing.CellBounds D4Packing.PackingBounds

noncomputable section

section Split

variable (K : Submodule ℝ E4)

/-- `(a, w) ↦ a + w` as a linear isometry from the `L²` product of `K` and `K^⊥` onto `ℝ⁴`. -/
def splitL : WithLp 2 (K × Kᗮ) ≃ₗᵢ[ℝ] E4 where
  toLinearEquiv := (WithLp.linearEquiv 2 ℝ (K × Kᗮ)).trans
    (Submodule.prodEquivOfIsCompl K Kᗮ K.isCompl_orthogonal)
  norm_map' x := by
    have h1 : ‖((x.fst : K) : E4) + ((x.snd : Kᗮ) : E4)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, norm_add_sq_real,
        Submodule.inner_right_of_mem_orthogonal x.fst.2 x.snd.2]
      simp only [mul_zero, add_zero, ← Submodule.norm_coe]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

/-- The splitting `K × K^⊥ ≃ ℝ⁴`, `(a, w) ↦ a + w`, as a measurable equivalence. -/
def splitE : K × Kᗮ ≃ᵐ E4 :=
  (MeasurableEquiv.toLp 2 (K × Kᗮ)).trans (splitL K).toHomeomorph.toMeasurableEquiv

theorem splitE_apply (p : K × Kᗮ) : splitE K p = (p.1 : E4) + (p.2 : E4) := rfl

theorem measurePreserving_splitE : MeasurePreserving (splitE K) volume volume :=
  (splitL K).measurePreserving.comp (WithLp.volume_preserving_toLp K Kᗮ)

end Split

section Polar

variable {V : Type*} [MeasurableSpace V] (μV : Measure V) [SigmaFinite μV]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

/-- The set `{(a, w) : w ≠ 0, (a, |w|) ∈ P, w/|w| ∈ s}`. -/
def polarSet (s : Set W) (P : Set (V × ℝ)) : Set (V × W) :=
  {p | p.2 ≠ 0 ∧ (p.1, ‖p.2‖) ∈ P ∧ ‖p.2‖⁻¹ • p.2 ∈ s}

theorem measurableSet_polarSet {s : Set W} (hs : MeasurableSet s) {P : Set (V × ℝ)}
    (hP : MeasurableSet P) : MeasurableSet (polarSet s P : Set (V × W)) := by
  refine ((measurableSet_singleton (0 : W)).compl.preimage measurable_snd).inter
    ((hP.preimage (measurable_fst.prodMk measurable_snd.norm)).inter
      (hs.preimage (measurable_snd.norm.inv.smul measurable_snd)))

omit [SigmaFinite μV] in
/-- Polar coordinates in `W`, fibred over `V`: the measure of `polarSet s P`. -/
theorem measure_polarSet {s : Set W} (hs : MeasurableSet s) {P : Set (V × ℝ)}
    (hP : MeasurableSet P) :
    (μV.prod volume) (polarSet s P) =
      (volume : Measure W).toSphere {e | (e : W) ∈ s} *
        ∫⁻ a, (∫⁻ r in {r : ℝ | 0 < r ∧ (a, r) ∈ P},
          ENNReal.ofReal (r ^ (Module.finrank ℝ W - 1))) ∂μV := by
  rw [Measure.prod_apply (measurableSet_polarSet hs hP), ← lintegral_const_mul' _ _
    (measure_ne_top _ _)]
  refine lintegral_congr fun a => ?_
  set Ta : Set W := {w | w ≠ 0 ∧ (a, ‖w‖) ∈ P ∧ ‖w‖⁻¹ • w ∈ s} with hTa
  have hpre : Prod.mk a ⁻¹' polarSet s P = Ta := rfl
  rw [hpre]
  have hmeasPa : MeasurableSet {r : Ioi (0 : ℝ) | (a, (r : ℝ)) ∈ P} :=
    hP.preimage (measurable_const.prodMk measurable_subtype_coe)
  have hs' : MeasurableSet {e : sphere (0 : W) 1 | (e :
      W) ∈ s} := hs.preimage measurable_subtype_coe
  set H := (homeomorphUnitSphereProd W).toMeasurableEquiv with hH
  have hHp : MeasurePreserving H ((volume : Measure W).comap (↑))
      ((volume : Measure W).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ W - 1))) :=
    Measure.measurePreserving_homeomorphUnitSphereProd volume
  have e1 : (Subtype.val : ({0}ᶜ : Set W) → W) '' (H ⁻¹'
      ({e : sphere (0 : W) 1 | (e : W) ∈ s} ×ˢ {r : Ioi (0 : ℝ) | (a, (r : ℝ)) ∈ P})) = Ta := by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [mem_preimage, mem_prod, mem_ofPred_eq, hH, Homeomorph.toMeasurableEquiv_coe,
        homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe] at hx
      exact ⟨x.2, by simpa using hx.2, by simpa using hx.1⟩
    · rintro ⟨hw, hP', hs''⟩
      refine ⟨⟨w, hw⟩, ?_, rfl⟩
      simp only [mem_preimage, mem_prod, mem_ofPred_eq, hH, Homeomorph.toMeasurableEquiv_coe,
        homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
      exact ⟨by simpa using hs'', by simpa using hP'⟩
  rw [← e1, ← comap_subtype_coe_apply (measurableSet_singleton (0 : W)).compl,
    hHp.measure_preimage_equiv, Measure.prod_prod]
  congr 1
  rw [Measure.volumeIoiPow, withDensity_apply _ hmeasPa,
    setLIntegral_subtype measurableSet_Ioi _ fun r : ℝ => ENNReal.ofReal (r ^ _)]
  congr 2
  ext r
  simp only [mem_image, mem_ofPred_eq, Subtype.exists, mem_Ioi, exists_and_right, exists_eq_right]
  tauto

end Polar

end

end D4Packing.Voronoi
