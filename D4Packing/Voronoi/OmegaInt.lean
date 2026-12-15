/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Voronoi.OmegaCore
import D4Packing.Voronoi.ThetaInt

/-!
# The integral for the fraction `Ω` of Lemma 2.3

For `h, f₂ > 0`, `c ≥ 0`, `T(u, v) = f₂² + f₃²u² + f₄²v²` and `K(λ, u, v) = h² + λ²T(u, v)`, the
integral of `c s³ λ²` over `B = {(s, λ, u, v) : s > 0, 0 < λ ≤ 1, 0 ≤ v ≤ u ≤ 1, s² K(λ, u, v) < 1}`
is `(c/8) 𝔼 ∫₀¹ λ² dλ / K(λ, u, v)²`, with `𝔼` (`Etri`) the uniform probability on the triangle
`0 ≤ v ≤ u ≤ 1`. With the change of variables `phi4` this gives `Ω` in the proof of Lemma 2.3.
-/

namespace D4Packing.Voronoi

open MeasureTheory Set Real D4Packing.CellBounds D4Packing.PackingBounds

noncomputable section

/-- `K(λ, u, v) = h² + λ² T(u, v)`. -/
def Kq (h f2 f3 f4 l u v : ℝ) : ℝ := h ^ 2 + l ^ 2 * Tq f2 f3 f4 u v

theorem Kq_pos {h f2 : ℝ} (hh : 0 < h) (h2 : 0 < f2) (f3 f4 l u v : ℝ) :
    0 < Kq h f2 f3 f4 l u v := by
  have := Tq_pos h2 f3 f4 u v
  unfold Kq
  positivity

/-- The domain `B` of the change of variables for `Ω`. -/
def Bset (h f2 f3 f4 : ℝ) : Set (Fin 4 → ℝ) :=
  {x | 0 < x 0 ∧ 0 < x 1 ∧ x 1 ≤ 1 ∧ 0 ≤ x 3 ∧ x 3 ≤ x 2 ∧ x 2 ≤ 1 ∧
    x 0 ^ 2 * Kq h f2 f3 f4 (x 1) (x 2) (x 3) < 1}

/-- The same domain in `ℝ × ℝ × ℝ × ℝ`. -/
def Rset (h f2 f3 f4 : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2.1 ∧ p.2.1 ≤ 1 ∧ 0 ≤ p.2.2.2 ∧ p.2.2.2 ≤ p.2.2.1 ∧ p.2.2.1 ≤ 1 ∧
    p.1 ^ 2 * Kq h f2 f3 f4 p.2.1 p.2.2.1 p.2.2.2 < 1}

theorem measurableSet_Bset (h f2 f3 f4 : ℝ) : MeasurableSet (Bset h f2 f3 f4) := by
  have hT : Continuous fun x : Fin 4 → ℝ => x 0 ^ 2 * Kq h f2 f3 f4 (x 1) (x 2) (x 3) := by
    unfold Kq Tq
    fun_prop
  refine (measurableSet_lt measurable_const (measurable_pi_apply 0)).inter ?_
  refine (measurableSet_lt measurable_const (measurable_pi_apply 1)).inter ?_
  refine (measurableSet_le (measurable_pi_apply 1) measurable_const).inter ?_
  refine (measurableSet_le measurable_const (measurable_pi_apply 3)).inter ?_
  refine (measurableSet_le (measurable_pi_apply 3) (measurable_pi_apply 2)).inter ?_
  refine (measurableSet_le (measurable_pi_apply 2) measurable_const).inter ?_
  exact measurableSet_lt hT.measurable measurable_const

theorem measurableSet_Rset (h f2 f3 f4 : ℝ) : MeasurableSet (Rset h f2 f3 f4) := by
  have hT : Continuous fun p : ℝ × ℝ × ℝ × ℝ => p.1 ^ 2 * Kq h f2 f3 f4 p.2.1 p.2.2.1 p.2.2.2 := by
    unfold Kq Tq
    fun_prop
  refine (measurableSet_lt measurable_const measurable_fst).inter ?_
  refine (measurableSet_lt measurable_const measurable_snd.fst).inter ?_
  refine (measurableSet_le measurable_snd.fst measurable_const).inter ?_
  refine (measurableSet_le measurable_const measurable_snd.snd.snd).inter ?_
  refine (measurableSet_le measurable_snd.snd.snd measurable_snd.snd.fst).inter ?_
  refine (measurableSet_le measurable_snd.snd.fst measurable_const).inter ?_
  exact measurableSet_lt hT.measurable measurable_const

/-- `(Fin 4 → ℝ) ≃ ℝ × ℝ × ℝ × ℝ`, `x ↦ (x 0, x 1, x 2, x 3)`, measure preserving. -/
def e4m : (Fin 4 → ℝ) ≃ᵐ ℝ × ℝ × ℝ × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e3)

theorem measurePreserving_e4m : MeasurePreserving e4m volume volume :=
  ((MeasurePreserving.id (volume : Measure ℝ)).prod measurePreserving_e3).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0)

/-- `∫₀^ρ c s³ ds = c ρ⁴ / 4`. -/
theorem lintegral_radial4 {c ρ : ℝ} (hc : 0 ≤ c) (hρ : 0 ≤ ρ) :
    ∫⁻ s in Ioo 0 ρ, ENNReal.ofReal (c * s ^ 3) = ENNReal.ofReal (c * ρ ^ 4 / 4) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρ,
      intervalIntegral.integral_const_mul, integral_pow]
    ring
  · exact ((continuous_const.mul (continuous_pow 3)).integrableOn_Icc (a := 0) (b := ρ)).mono_set
      Ioo_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have := hs.1.le
    positivity

theorem Etri_const_mul (a : ℝ) (g : ℝ → ℝ → ℝ) : (Etri fun u v => a * g u v) = a * Etri g := by
  unfold Etri
  simp_rw [intervalIntegral.integral_const_mul]
  ring

/-- For `g` continuous and nonnegative, `∫_{0 ≤ v ≤ u ≤ 1} g = Etri g / 2`. -/
theorem lintegral_tri {g : ℝ → ℝ → ℝ} (hgc : Continuous fun p : ℝ × ℝ => g p.1 p.2)
    (hg0 : ∀ u v, 0 ≤ g u v) :
    ∫⁻ p : ℝ × ℝ, {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1 ∧ q.1 ≤ 1}.indicator
      (fun q => ENNReal.ofReal (g q.1 q.2)) p = ENNReal.ofReal (Etri g / 2) := by
  have step3 : ∀ u : ℝ, ∫⁻ v, {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1 ∧ q.1 ≤ 1}.indicator
      (fun q => ENNReal.ofReal (g q.1 q.2)) (u, v) =
      (Icc (0 : ℝ) 1).indicator (fun u => ENNReal.ofReal (∫ v in (0 : ℝ)..u, g u v)) u := by
    intro u
    by_cases hu : u ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hu]
      have e : (fun v => {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1 ∧ q.1 ≤ 1}.indicator
          (fun q => ENNReal.ofReal (g q.1 q.2)) (u, v)) =
          (Icc 0 u).indicator fun v => ENNReal.ofReal (g u v) := by
        funext v
        by_cases hv : v ∈ Icc 0 u
        · rw [indicator_of_mem hv, indicator_of_mem
            (show (u, v) ∈ {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1 ∧ q.1 ≤ 1} from ⟨hv.1, hv.2, hu.2⟩)]
        · rw [indicator_of_notMem hv, indicator_of_notMem
            (show (u, v) ∉ {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1 ∧ q.1 ≤ 1} from
              fun h => hv ⟨h.1, h.2.1⟩)]
      rw [e, lintegral_indicator measurableSet_Icc,
        ← Measure.restrict_congr_set (Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := u)),
        intervalIntegral.integral_of_le hu.1, ofReal_integral_eq_lintegral_ofReal]
      · exact (hgc.comp (Continuous.prodMk_right u)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      · filter_upwards with v
        exact hg0 u v
    · rw [indicator_of_notMem hu]
      have e : (fun v => {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1 ∧ q.1 ≤ 1}.indicator
          (fun q => ENNReal.ofReal (g q.1 q.2)) (u, v)) = fun _ => 0 := by
        funext v
        exact indicator_of_notMem (fun h => hu ⟨h.1.trans h.2.1, h.2.2⟩) _
      rw [e, lintegral_zero]
  have hF : Continuous fun u : ℝ => ∫ v in (0 : ℝ)..u, g u v := by
    have h := intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume) (a₀ := 0)
      (f := fun u v => g u v) (show Continuous (Function.uncurry fun u v => g u v) from hgc)
    exact h.comp (continuous_id.prodMk continuous_id)
  have hF0 : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ ∫ v in (0 : ℝ)..u, g u v := fun u hu =>
    intervalIntegral.integral_nonneg hu.1 fun v _ => hg0 u v
  rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl,
    lintegral_prod _ ((Measurable.ennreal_ofReal hgc.measurable).indicator ?_).aemeasurable]
  · simp_rw [step3]
    rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      unfold Etri
      ring
    · exact hF.integrableOn_Icc
    · exact (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hF0)
  · refine (measurableSet_le measurable_const measurable_snd).inter ?_
    exact (measurableSet_le measurable_snd measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)

/-- The integral of `c s³ λ²` over `B` is `(c/8) 𝔼 ∫₀¹ λ² dλ / K(λ, u, v)²`, the computation of
`Ω` in the proof of Lemma 2.3. -/
theorem lintegral_Bset {h f2 : ℝ} (hh : 0 < h) (h2 : 0 < f2) (f3 f4 : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ x in Bset h f2 f3 f4, ENNReal.ofReal (c * (x 0 ^ 3 * x 1 ^ 2)) =
      ENNReal.ofReal (c / 8 * Etri fun u v =>
        ∫ l in (0 : ℝ)..1, l ^ 2 / Kq h f2 f3 f4 l u v ^ 2) := by
  set G : ℝ → ℝ → ℝ := fun u v => ∫ l in (0 : ℝ)..1, l ^ 2 / Kq h f2 f3 f4 l u v ^ 2 with hG
  have hK : Continuous fun p : ℝ × ℝ × ℝ => p.1 ^ 2 / Kq h f2 f3 f4 p.1 p.2.1 p.2.2 ^ 2 := by
    refine Continuous.div (by fun_prop) (by unfold Kq Tq; fun_prop) fun p => ?_
    exact (pow_pos (Kq_pos hh h2 f3 f4 _ _ _) 2).ne'
  have hk0 : ∀ l u v, 0 ≤ l ^ 2 / Kq h f2 f3 f4 l u v ^ 2 := fun l u v => by positivity
  have hGc : Continuous fun p : ℝ × ℝ => G p.1 p.2 := by
    simp only [hG]
    have := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun (p : ℝ × ℝ) (l : ℝ) => l ^ 2 / Kq h f2 f3 f4 l p.1 p.2 ^ 2)
      (show Continuous (Function.uncurry fun (p : ℝ × ℝ) (l : ℝ) =>
          l ^ 2 / Kq h f2 f3 f4 l p.1 p.2 ^ 2) from
        hK.comp (continuous_snd.prodMk continuous_fst)) 0 1
    exact this
  have hG0 : ∀ u v, 0 ≤ G u v := fun u v =>
    intervalIntegral.integral_nonneg zero_le_one fun l _ => hk0 l u v
  -- pass to coordinates in `ℝ × ℝ × ℝ × ℝ`
  have step1 : ∫⁻ x in Bset h f2 f3 f4, ENNReal.ofReal (c * (x 0 ^ 3 * x 1 ^ 2)) =
      ∫⁻ p, (Rset h f2 f3 f4).indicator (fun p =>
          ENNReal.ofReal (c * (p.1 ^ 3 * p.2.1 ^ 2))) p := by
    rw [← lintegral_indicator (measurableSet_Bset h f2 f3 f4),
      ← measurePreserving_e4m.lintegral_comp_emb e4m.measurableEmbedding]
    congr 1
  have hmeas : Measurable ((Rset h f2 f3 f4).indicator
      fun p : ℝ × ℝ × ℝ × ℝ => ENNReal.ofReal (c * (p.1 ^ 3 * p.2.1 ^ 2))) :=
    (Measurable.ennreal_ofReal (by fun_prop)).indicator (measurableSet_Rset h f2 f3 f4)
  set Q : Set (ℝ × ℝ × ℝ) :=
    {q | 0 < q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ q.2.1 ∧ q.2.1 ≤ 1} with hQ
  have hQm : MeasurableSet Q := by
    refine (measurableSet_lt measurable_const measurable_fst).inter ?_
    refine (measurableSet_le measurable_fst measurable_const).inter ?_
    refine (measurableSet_le measurable_const measurable_snd.snd).inter ?_
    refine (measurableSet_le measurable_snd.snd measurable_snd.fst).inter ?_
    exact measurableSet_le measurable_snd.fst measurable_const
  -- integrate in `s` first
  have step2 : ∀ q : ℝ × ℝ × ℝ, ∫⁻ s, (Rset h f2 f3 f4).indicator
      (fun p => ENNReal.ofReal (c * (p.1 ^ 3 * p.2.1 ^ 2))) (s, q) =
      Q.indicator (fun q => ENNReal.ofReal (c / 4 * (q.1 ^ 2 / Kq h f2 f3 f4 q.1 q.2.1 q.2.2 ^ 2)))
        q := by
    intro q
    by_cases hq : q ∈ Q
    · rw [indicator_of_mem hq]
      have hKp := Kq_pos hh h2 f3 f4 q.1 q.2.1 q.2.2
      have e : (fun s => (Rset h f2 f3 f4).indicator
          (fun p => ENNReal.ofReal (c * (p.1 ^ 3 * p.2.1 ^ 2))) (s, q)) =
          (Ioo 0 (1 / √(Kq h f2 f3 f4 q.1 q.2.1 q.2.2))).indicator
            fun s => ENNReal.ofReal (c * q.1 ^ 2 * s ^ 3) := by
        funext s
        rw [← slice_eq hKp]
        by_cases hs : 0 < s ∧ s ^ 2 * Kq h f2 f3 f4 q.1 q.2.1 q.2.2 < 1
        · rw [indicator_of_mem (show s ∈ {s : ℝ | 0 < s ∧ s ^ 2 * Kq h f2 f3 f4 q.1 q.2.1 q.2.2 < 1}
              from hs),
            indicator_of_mem (show (s, q) ∈ Rset h f2 f3 f4 from
              ⟨hs.1, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2, hs.2⟩)]
          congr 1
          ring
        · rw [indicator_of_notMem (show s ∉ {s : ℝ | 0 < s ∧
              s ^ 2 * Kq h f2 f3 f4 q.1 q.2.1 q.2.2 < 1} from hs),
            indicator_of_notMem (show (s, q) ∉ Rset h f2 f3 f4 from
              fun hm => hs ⟨hm.1, hm.2.2.2.2.2.2⟩)]
      rw [e, lintegral_indicator measurableSet_Ioo,
        lintegral_radial4 (by have := hc; positivity) (by positivity)]
      congr 1
      have hs4 : √(Kq h f2 f3 f4 q.1 q.2.1 q.2.2) ^ 4 = Kq h f2 f3 f4 q.1 q.2.1 q.2.2 ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hKp.le]
      rw [div_pow, one_pow, hs4]
      field_simp
    · rw [indicator_of_notMem hq]
      have e : (fun s => (Rset h f2 f3 f4).indicator
          (fun p => ENNReal.ofReal (c * (p.1 ^ 3 * p.2.1 ^ 2))) (s, q)) = fun _ => 0 := by
        funext s
        exact indicator_of_notMem
          (fun hm => hq ⟨hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1⟩) _
      rw [e, lintegral_zero]
  -- then in `λ`
  have step3 : ∀ w : ℝ × ℝ, ∫⁻ l, Q.indicator
      (fun q => ENNReal.ofReal (c / 4 * (q.1 ^ 2 / Kq h f2 f3 f4 q.1 q.2.1 q.2.2 ^ 2))) (l, w) =
      {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1 ∧ q.1 ≤ 1}.indicator
        (fun q => ENNReal.ofReal (c / 4 * G q.1 q.2)) w := by
    intro w
    by_cases hw : w ∈ {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1 ∧ q.1 ≤ 1}
    · rw [indicator_of_mem hw]
      have e : (fun l => Q.indicator
          (fun q =>
              ENNReal.ofReal (c / 4 * (q.1 ^ 2 / Kq h f2 f3 f4 q.1 q.2.1 q.2.2 ^ 2))) (l, w)) =
          (Ioc 0 1).indicator fun l => ENNReal.ofReal (c / 4 *
              (l ^ 2 / Kq h f2 f3 f4 l w.1 w.2 ^ 2)) := by
        funext l
        by_cases hl : l ∈ Ioc (0 : ℝ) 1
        · rw [indicator_of_mem hl, indicator_of_mem
            (show (l, w) ∈ Q from ⟨hl.1, hl.2, hw.1, hw.2.1, hw.2.2⟩)]
        · rw [indicator_of_notMem hl, indicator_of_notMem
            (show (l, w) ∉ Q from fun hm => hl ⟨hm.1, hm.2.1⟩)]
      have hc' : Continuous fun l : ℝ => c / 4 * (l ^ 2 / Kq h f2 f3 f4 l w.1 w.2 ^ 2) :=
        continuous_const.mul (hK.comp (continuous_id.prodMk continuous_const))
      rw [e, lintegral_indicator measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal]
      · congr 1
        rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul]
      · exact hc'.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      · filter_upwards with l
        exact mul_nonneg (by positivity) (hk0 l w.1 w.2)
    · rw [indicator_of_notMem hw]
      have e : (fun l => Q.indicator
          (fun q =>
              ENNReal.ofReal (c / 4 * (q.1 ^ 2 / Kq h f2 f3 f4 q.1 q.2.1 q.2.2 ^ 2))) (l, w)) =
          fun _ => 0 := by
        funext l
        exact indicator_of_notMem (fun hm => hw ⟨hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2⟩) _
      rw [e, lintegral_zero]
  have hmQ : Measurable (Q.indicator
      fun q : ℝ × ℝ × ℝ =>
          ENNReal.ofReal (c / 4 * (q.1 ^ 2 / Kq h f2 f3 f4 q.1 q.2.1 q.2.2 ^ 2))) :=
    (Measurable.ennreal_ofReal (continuous_const.mul hK).measurable).indicator hQm
  rw [step1, show (volume : Measure (ℝ × ℝ × ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl,
    lintegral_prod_symm _ hmeas.aemeasurable]
  simp_rw [step2]
  rw [show (volume : Measure (ℝ × ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl,
    lintegral_prod_symm _ hmQ.aemeasurable]
  simp_rw [step3]
  rw [lintegral_tri (g := fun u v => c / 4 * G u v) (continuous_const.mul hGc)
    (fun u v => mul_nonneg (by positivity) (hG0 u v)), Etri_const_mul]
  congr 1
  ring

end

end D4Packing.Voronoi
