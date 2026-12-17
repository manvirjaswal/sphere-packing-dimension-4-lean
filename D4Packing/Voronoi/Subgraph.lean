/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Voronoi.Profile

/-!
# Coordinates from a frame, and subgraphs, for Lemma 2.3 with two and three sites

Measure-theoretic tools for the densities of Lemma 2.3 when `k ≤ 2`, with no hypothesis. An
orthonormal frame of a subspace `L` of dimension `n` gives a measure-preserving copy of `ℝⁿ`; the
profile formula `volume_of_profile` holds with the subspace `D` replaced by any measure-preserving
copy `V` of it; and two subgraph formulas,
`∫∫_Q r = vol₄{(c, r, v) : (c, r) ∈ Q, 0 ≤ v ≤ r}` for `c ∈ ℝ²` and
`∫∫_Q r² = 2 vol₄{(c, r, u, v) : (c, r) ∈ Q, 0 ≤ v ≤ u ≤ r}` for `c ∈ ℝ`.
-/

namespace D4Packing.Voronoi

open MeasureTheory Metric Set Real D4Packing.CellBounds D4Packing.PackingBounds

noncomputable section

/-- An orthonormal family `v` of `n` vectors of a subspace `L` of dimension `n` gives a
measure-preserving equivalence `ℝⁿ ≃ L`, `c ↦ Σ cᵢ vᵢ`. -/
theorem exists_frame_equiv {L : Submodule ℝ E4} {n : ℕ} (hL : Module.finrank ℝ L = n)
    (v : Fin n → E4) (hv : Orthonormal ℝ v) (hmem : ∀ i, v i ∈ L) :
    ∃ Φ : (Fin n → ℝ) ≃ᵐ L, MeasurePreserving Φ volume volume ∧
      ∀ c : Fin n → ℝ, ((Φ c : L) : E4) = ∑ i, c i • v i := by
  have hon : Orthonormal ℝ (fun i => (⟨v i, hmem i⟩ : L)) := by
    rw [orthonormal_iff_ite] at hv ⊢
    intro i j
    rw [Submodule.coe_inner]
    exact hv i j
  let b : OrthonormalBasis (Fin n) ℝ L := OrthonormalBasis.mk hon (top_le_iff.2
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hL])))
  refine ⟨(MeasurableEquiv.toLp 2 (Fin n → ℝ)).trans b.measurableEquiv.symm, ?_, ?_⟩
  · exact b.measurePreserving_measurableEquiv.symm.comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm
  · intro c
    have e : ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).trans b.measurableEquiv.symm) c =
        b.repr.symm (WithLp.toLp 2 c) := rfl
    rw [e, ← b.sum_repr_symm]
    simp [b, OrthonormalBasis.coe_mk]

/-- `volume_of_profile` with the subspace `D` replaced by a measure-preserving copy `V` of it. -/
theorem volume_of_profile' {V : Type*} [MeasurableSpace V] {μV : Measure V} [SigmaFinite μV]
    (D : Submodule ℝ E4) [Nontrivial Dᗮ] (κ : V ≃ᵐ D) (hκ : MeasurePreserving κ μV volume)
    {T : Set E4} {s : Set Dᗮ} (hs : MeasurableSet s) {P : Set (V × ℝ)} (hP : MeasurableSet P)
    (hT : ∀ (c : V) (w : Dᗮ), w ≠ 0 →
      (((κ c : D) : E4) + (w : E4) ∈ T ↔ (c, ‖w‖) ∈ P ∧ ‖w‖⁻¹ • w ∈ s)) :
    volume T = (volume : Measure Dᗮ).toSphere {e | (e : Dᗮ) ∈ s} *
      ∫⁻ c, (∫⁻ r in {r : ℝ | 0 < r ∧ (c, r) ∈ P},
        ENNReal.ofReal (r ^ (Module.finrank ℝ Dᗮ - 1))) ∂μV := by
  set S : V × Dᗮ ≃ᵐ E4 := (κ.prodCongr (MeasurableEquiv.refl Dᗮ)).trans (splitE D) with hS
  have hSm : MeasurePreserving S (μV.prod volume) volume :=
    (measurePreserving_splitE D).comp (hκ.prod (MeasurePreserving.id volume))
  have hSa : ∀ p : V × Dᗮ, S p = ((κ p.1 : D) : E4) + (p.2 : E4) := fun p => rfl
  rw [← hSm.measure_preimage_equiv, ← measure_polarSet μV hs hP]
  have h1 : polarSet s P ⊆ S ⁻¹' T := by
    rintro ⟨c, w⟩ ⟨hw, hP', hs'⟩
    rw [mem_preimage, hSa]
    exact (hT c w hw).2 ⟨hP', hs'⟩
  have h2 : S ⁻¹' T ⊆ polarSet s P ∪ (univ ×ˢ {0}) := by
    rintro ⟨c, w⟩ h
    by_cases hw : w = 0
    · exact Or.inr ⟨mem_univ _, hw⟩
    · rw [mem_preimage, hSa] at h
      exact Or.inl ⟨hw, ((hT c w hw).1 h).1, ((hT c w hw).1 h).2⟩
  have h0 : (μV.prod (volume : Measure Dᗮ)) (univ ×ˢ {0}) = 0 := by
    rw [Measure.prod_prod, measure_singleton, mul_zero]
  refine le_antisymm ?_ (measure_mono h1)
  calc (μV.prod volume) (S ⁻¹' T) ≤ (μV.prod volume) (polarSet s P ∪ (univ ×ˢ {0})) :=
        measure_mono h2
    _ ≤ (μV.prod volume) (polarSet s P) + (μV.prod volume) (univ ×ˢ ({0} : Set Dᗮ)) :=
        measure_union_le _ _
    _ = _ := by rw [h0, add_zero]

theorem lintegral_Icc_id {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ u in Icc 0 r, ENNReal.ofReal u = ENNReal.ofReal (r ^ 2 / 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr, integral_id]
    ring
  · exact (continuous_id.integrableOn_Icc)
  · exact (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun u hu => hu.1)

/-- The slice integral, with the point `r = 0` harmless. -/
theorem lintegral_slice_eq {S : Set ℝ} (hS : MeasurableSet S) (hS0 : S ⊆ Ici 0) {f : ℝ → ENNReal}
    (hf0 : f 0 = 0) :
    ∫⁻ r in {r | 0 < r ∧ r ∈ S}, f r = ∫⁻ r, S.indicator f r := by
  rw [← lintegral_indicator
      (show MeasurableSet {r : ℝ | 0 < r ∧ r ∈ S} from measurableSet_Ioi.inter hS)]
  refine lintegral_congr fun r => ?_
  by_cases h : r ∈ S
  · have h0 := hS0 h
    rw [Set.indicator_of_mem h]
    rcases (mem_Ici.1 h0).lt_or_eq with h1 | h1
    · rw [Set.indicator_of_mem (show r ∈ {r | 0 < r ∧ r ∈ S} from ⟨h1, h⟩)]
    · subst h1
      rw [hf0, Set.indicator_of_notMem (show (0 : ℝ) ∉ {r : ℝ | 0 < r ∧ r ∈ S} from
        fun h' => lt_irrefl _ h'.1)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h h'.2)]

/-- `ℝ⁴ ≃ (ℝ × ℝ) × (ℝ × ℝ)`, `y ↦ ((y 0, y 1), (y 2, y 3))`. -/
def e22 : (Fin 4 → ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) := e4m.trans MeasurableEquiv.prodAssoc.symm

theorem measurePreserving_e22 : MeasurePreserving e22 volume volume :=
  (MeasurePreserving.symm _ ⟨MeasurableEquiv.prodAssoc.measurable,
    Measure.prodAssoc_prod (μ := (volume : Measure ℝ)) (ν := volume) (τ :=
        (volume : Measure (ℝ × ℝ)))⟩).comp
    measurePreserving_e4m

/-- The subgraph formula with weight `r` and two base coordinates. -/
theorem lintegral_subgraph2 {Q : Set ((ℝ × ℝ) × ℝ)} (hQ : MeasurableSet Q) (hQ0 : ∀ q ∈ Q,
    0 ≤ q.2) :
    ∫⁻ p : ℝ × ℝ, (∫⁻ r in {r : ℝ | 0 < r ∧ (p, r) ∈ Q}, ENNReal.ofReal (r ^ (2 - 1))) =
      volume {y : Fin 4 → ℝ | ((y 0, y 1), y 2) ∈ Q ∧ 0 ≤ y 3 ∧ y 3 ≤ y 2} := by
  set Z : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {z | (z.1, z.2.1) ∈ Q ∧ 0 ≤ z.2.2 ∧ z.2.2 ≤ z.2.1} with hZ
  have hZm : MeasurableSet Z :=
    (hQ.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).inter
      ((measurableSet_le measurable_const (measurable_snd.comp measurable_snd)).inter
        (measurableSet_le (measurable_snd.comp measurable_snd)
            (measurable_fst.comp measurable_snd)))
  have hpre : e22 ⁻¹' Z = {y : Fin 4 → ℝ | ((y 0, y 1), y 2) ∈ Q ∧ 0 ≤ y 3 ∧ y 3 ≤ y 2} := rfl
  rw [← hpre, measurePreserving_e22.measure_preimage_equiv,
    show (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))) = (volume : Measure (ℝ × ℝ)).prod volume from rfl,
    Measure.prod_apply hZm]
  refine lintegral_congr fun p => ?_
  have hQp : MeasurableSet {r : ℝ | (p, r) ∈ Q} := hQ.preimage (measurable_const.prodMk
      measurable_id)
  rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl,
    Measure.prod_apply (hZm.preimage measurable_prodMk_left)]
  rw [show {r : ℝ | 0 < r ∧ (p, r) ∈ Q} = {r | 0 < r ∧ r ∈ {r : ℝ | (p, r) ∈ Q}} from rfl,
    lintegral_slice_eq hQp (fun r hr => hQ0 _ hr) (by simp)]
  refine lintegral_congr fun r => ?_
  by_cases h : r ∈ {r : ℝ | (p, r) ∈ Q}
  · rw [Set.indicator_of_mem h]
    have e : Prod.mk r ⁻¹' (Prod.mk p ⁻¹' Z) = Icc 0 r := by
      ext v
      simp only [mem_preimage, hZ, mem_ofPred_eq, mem_Icc]
      exact ⟨fun h' => h'.2, fun h' => ⟨h, h'⟩⟩
    rw [e, Real.volume_Icc, sub_zero, pow_one]
  · rw [Set.indicator_of_notMem h]
    have e : Prod.mk r ⁻¹' (Prod.mk p ⁻¹' Z) = ∅ := by
      ext v
      simp only [mem_preimage, hZ, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h' => h h'.1
    rw [e, measure_empty]

/-- The subgraph formula with weight `r²` and one base coordinate. -/
theorem lintegral_subgraph1 {Q : Set (ℝ × ℝ)} (hQ : MeasurableSet Q) (hQ0 : ∀ q ∈ Q, 0 ≤ q.2) :
    ∫⁻ c : ℝ, (∫⁻ r in {r : ℝ | 0 < r ∧ (c, r) ∈ Q}, ENNReal.ofReal (r ^ (3 - 1))) =
      2 * volume {y : Fin 4 → ℝ | (y 0, y 1) ∈ Q ∧ 0 ≤ y 3 ∧ y 3 ≤ y 2 ∧ y 2 ≤ y 1} := by
  set Z : Set (ℝ × ℝ × ℝ × ℝ) := {z | (z.1, z.2.1) ∈ Q ∧ 0 ≤ z.2.2.2 ∧ z.2.2.2 ≤ z.2.2.1 ∧
    z.2.2.1 ≤ z.2.1} with hZ
  have m3 : Measurable fun z : ℝ × ℝ × ℝ × ℝ => z.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have m2 : Measurable fun z : ℝ × ℝ × ℝ × ℝ => z.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have m1 : Measurable fun z : ℝ × ℝ × ℝ × ℝ => z.2.1 := measurable_fst.comp measurable_snd
  have hZm : MeasurableSet Z :=
    (hQ.preimage (measurable_fst.prodMk m1)).inter
      ((measurableSet_le measurable_const m3).inter ((measurableSet_le m3 m2).inter
        (measurableSet_le m2 m1)))
  have hpre : e4m ⁻¹' Z = {y : Fin 4 → ℝ | (y 0, y 1) ∈ Q ∧ 0 ≤ y 3 ∧ y 3 ≤ y 2 ∧ y 2 ≤ y 1} := rfl
  rw [← hpre, measurePreserving_e4m.measure_preimage_equiv,
    show (volume : Measure (ℝ × ℝ × ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl,
    Measure.prod_apply hZm, ← lintegral_const_mul _ ?_]
  swap
  · exact (measurable_measure_prodMk_left hZm)
  refine lintegral_congr fun c => ?_
  have hQp : MeasurableSet {r : ℝ | (c, r) ∈ Q} := hQ.preimage (measurable_const.prodMk
      measurable_id)
  rw [show (volume : Measure (ℝ × ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl,
    Measure.prod_apply (hZm.preimage measurable_prodMk_left), ← lintegral_const_mul _ ?_]
  swap
  · exact measurable_measure_prodMk_left (hZm.preimage measurable_prodMk_left)
  rw [show {r : ℝ | 0 < r ∧ (c, r) ∈ Q} = {r | 0 < r ∧ r ∈ {r : ℝ | (c, r) ∈ Q}} from rfl,
    lintegral_slice_eq hQp (fun r hr => hQ0 _ hr) (by simp)]
  refine lintegral_congr fun r => ?_
  by_cases h : r ∈ {r : ℝ | (c, r) ∈ Q}
  · rw [Set.indicator_of_mem h]
    have hr : 0 ≤ r := hQ0 _ h
    set Y : Set (ℝ × ℝ) := Prod.mk r ⁻¹' (Prod.mk c ⁻¹' Z) with hY
    have hYm : MeasurableSet Y := (hZm.preimage
        measurable_prodMk_left).preimage measurable_prodMk_left
    have hYe : Y = {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1 ∧ q.1 ≤ r} := by
      ext q
      simp only [hY, hZ, mem_preimage, mem_ofPred_eq]
      exact ⟨fun h' => h'.2, fun h' => ⟨h, h'⟩⟩
    rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl,
      Measure.prod_apply hYm]
    have e2 : ∀ u : ℝ, volume (Prod.mk u ⁻¹' Y) = (Icc 0 r).indicator ENNReal.ofReal u := by
      intro u
      by_cases hu : u ∈ Icc 0 r
      · rw [Set.indicator_of_mem hu]
        have : Prod.mk u ⁻¹' Y = Icc 0 u := by
          ext v
          simp only [hYe, mem_preimage, mem_ofPred_eq, mem_Icc]
          exact ⟨fun h' => ⟨h'.1, h'.2.1⟩, fun h' => ⟨h'.1, h'.2, hu.2⟩⟩
        rw [this, Real.volume_Icc, sub_zero]
      · rw [Set.indicator_of_notMem hu]
        have : Prod.mk u ⁻¹' Y = ∅ := by
          ext v
          simp only [hYe, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          intro h'
          exact hu ⟨h'.1.trans h'.2.1, h'.2.2⟩
        rw [this, measure_empty]
    simp_rw [e2]
    rw [lintegral_indicator measurableSet_Icc, lintegral_Icc_id hr, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  · rw [Set.indicator_of_notMem h]
    have e : Prod.mk r ⁻¹' (Prod.mk c ⁻¹' Z) = ∅ := by
      ext v
      simp only [mem_preimage, hZ, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h' => h h'.1
    rw [e, measure_empty, mul_zero]

end

end D4Packing.Voronoi
