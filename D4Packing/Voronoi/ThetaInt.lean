/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import D4Packing.Voronoi.ThetaCore
import D4Packing.Cells.Flags.Defs

/-!
# The integral for the fraction `Θ`

For the formula for `Θ` in Lemma 2.3: for `f₂ > 0`, `c ≥ 0` and `T(u, v) = f₂² + f₃²u² + f₄²v²`,
the integral of `c r²` over `A = {(r, u, v) : r > 0, 0 ≤ v ≤ u ≤ 1, r² T(u, v) < 1}` is
`(c/6) 𝔼 T^{-3/2}`, where `𝔼` (`Etri`) is the expectation for the uniform probability on the
triangle `0 ≤ v ≤ u ≤ 1`.
-/

namespace D4Packing.Voronoi

open MeasureTheory Set Real D4Packing.CellBounds D4Packing.PackingBounds

noncomputable section

/-- The quadratic form `T(u, v) = f₂² + f₃²u² + f₄²v²`. -/
def Tq (f2 f3 f4 u v : ℝ) : ℝ := f2 ^ 2 + f3 ^ 2 * u ^ 2 + f4 ^ 2 * v ^ 2

theorem Tq_pos {f2 : ℝ} (h2 : 0 < f2) (f3 f4 u v : ℝ) : 0 < Tq f2 f3 f4 u v := by
  unfold Tq
  positivity

theorem continuous_Tq (f2 f3 f4 : ℝ) : Continuous fun p : ℝ × ℝ => Tq f2 f3 f4 p.1 p.2 := by
  unfold Tq
  fun_prop

/-- The domain `A` of the change of variables for `Θ`. -/
def Aset (f2 f3 f4 : ℝ) : Set (Fin 3 → ℝ) :=
  {x | 0 < x 0 ∧ 0 ≤ x 2 ∧ x 2 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 0 ^ 2 * Tq f2 f3 f4 (x 1) (x 2) < 1}

/-- The domain `A` as a subset of `ℝ × ℝ × ℝ`. -/
def Sset (f2 f3 f4 : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ p.2.1 ∧ p.2.1 ≤ 1 ∧ p.1 ^ 2 * Tq f2 f3 f4 p.2.1 p.2.2 < 1}

theorem measurableSet_Sset (f2 f3 f4 : ℝ) : MeasurableSet (Sset f2 f3 f4) := by
  have hT : Continuous fun p : ℝ × ℝ × ℝ => p.1 ^ 2 * Tq f2 f3 f4 p.2.1 p.2.2 := by
    unfold Tq
    fun_prop
  refine (measurableSet_lt measurable_const measurable_fst).inter ?_
  refine (measurableSet_le measurable_const measurable_snd.snd).inter ?_
  refine (measurableSet_le measurable_snd.snd measurable_snd.fst).inter ?_
  refine (measurableSet_le measurable_snd.fst measurable_const).inter ?_
  exact measurableSet_lt hT.measurable measurable_const

theorem measurableSet_Aset (f2 f3 f4 : ℝ) : MeasurableSet (Aset f2 f3 f4) := by
  have hT : Continuous fun x : Fin 3 → ℝ => x 0 ^ 2 * Tq f2 f3 f4 (x 1) (x 2) := by
    unfold Tq
    fun_prop
  refine (measurableSet_lt measurable_const (measurable_pi_apply 0)).inter ?_
  refine (measurableSet_le measurable_const (measurable_pi_apply 2)).inter ?_
  refine (measurableSet_le (measurable_pi_apply 2) (measurable_pi_apply 1)).inter ?_
  refine (measurableSet_le (measurable_pi_apply 1) measurable_const).inter ?_
  exact measurableSet_lt hT.measurable measurable_const

/-- The measure-preserving identification `x ↦ (x 0, x 1, x 2)` of `Fin 3 → ℝ` with
`ℝ × ℝ × ℝ`. -/
def e3 : (Fin 3 → ℝ) ≃ᵐ ℝ × ℝ × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow)

theorem measurePreserving_e3 : MeasurePreserving e3 volume volume :=
  ((MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)

theorem lintegral_radial {c ρ : ℝ} (hc : 0 ≤ c) (hρ : 0 ≤ ρ) :
    ∫⁻ r in Ioo 0 ρ, ENNReal.ofReal (c * r ^ 2) = ENNReal.ofReal (c * ρ ^ 3 / 3) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρ,
      intervalIntegral.integral_const_mul, integral_pow]
    ring
  · exact ((continuous_const.mul (continuous_pow 2)).integrableOn_Icc (a := 0) (b := ρ)).mono_set
      Ioo_subset_Icc_self
  · filter_upwards with r
    positivity

theorem slice_eq {T : ℝ} (hT : 0 < T) : {r : ℝ | 0 < r ∧ r ^ 2 * T < 1} = Ioo 0 (1 / √T) := by
  ext r
  simp only [mem_ofPred_eq, mem_Ioo]
  have hs : 0 < √T := Real.sqrt_pos.2 hT
  refine and_congr_right fun hr => ?_
  rw [lt_div_iff₀ hs]
  have h := sq_lt_one_iff₀ (show 0 ≤ r * √T by positivity)
  rw [mul_pow, Real.sq_sqrt hT.le] at h
  exact h

/-- The integral for `Θ`: `∫_A c r² = (c/6) 𝔼 T^{-3/2}`. -/
theorem lintegral_Aset {f2 : ℝ} (h2 : 0 < f2) (f3 f4 : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ x in Aset f2 f3 f4, ENNReal.ofReal (c * x 0 ^ 2) =
      ENNReal.ofReal (c / 6 * Etri fun u v => √(Tq f2 f3 f4 u v) ^ (-3 : ℤ)) := by
  set g : ℝ → ℝ → ℝ := fun u v => √(Tq f2 f3 f4 u v) ^ (-3 : ℤ) with hg
  have hgc : Continuous fun p : ℝ × ℝ => g p.1 p.2 := by
    simp only [hg]
    refine Continuous.zpow₀ (continuous_Tq f2 f3 f4).sqrt _ fun p => Or.inl ?_
    exact (Real.sqrt_pos.2 (Tq_pos h2 f3 f4 p.1 p.2)).ne'
  have hg0 : ∀ u v, 0 ≤ g u v := fun u v => by simp only [hg]; positivity
  -- pass to `ℝ × ℝ × ℝ`
  have step1 : ∫⁻ x in Aset f2 f3 f4, ENNReal.ofReal (c * x 0 ^ 2) =
      ∫⁻ p, (Sset f2 f3 f4).indicator (fun p => ENNReal.ofReal (c * p.1 ^ 2)) p := by
    rw [← lintegral_indicator (measurableSet_Aset f2 f3 f4),
      ← measurePreserving_e3.lintegral_comp_emb e3.measurableEmbedding]
    congr 1
  -- integrate in `r` first
  have hmeas : Measurable ((Sset f2 f3 f4).indicator fun p : ℝ × ℝ × ℝ =>
      ENNReal.ofReal (c * p.1 ^ 2)) :=
    (Measurable.ennreal_ofReal (by fun_prop)).indicator (measurableSet_Sset f2 f3 f4)
  have step2 : ∀ q : ℝ × ℝ, ∫⁻ r, (Sset f2 f3 f4).indicator
      (fun p => ENNReal.ofReal (c * p.1 ^ 2)) (r, q) =
      {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1 ∧ q.1 ≤ 1}.indicator
        (fun q => ENNReal.ofReal (c / 3 * g q.1 q.2)) q := by
    intro q
    by_cases hq : 0 ≤ q.2 ∧ q.2 ≤ q.1 ∧ q.1 ≤ 1
    · rw [indicator_of_mem (show q ∈ {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1 ∧ q.1 ≤ 1} from hq)]
      have hT := Tq_pos h2 f3 f4 q.1 q.2
      have e : (fun r => (Sset f2 f3 f4).indicator (fun p => ENNReal.ofReal (c * p.1 ^ 2)) (r, q)) =
          (Ioo 0 (1 / √(Tq f2 f3 f4 q.1 q.2))).indicator fun r => ENNReal.ofReal (c * r ^ 2) := by
        funext r
        rw [← slice_eq hT]
        by_cases hr : 0 < r ∧ r ^ 2 * Tq f2 f3 f4 q.1 q.2 < 1
        · rw [indicator_of_mem (show r ∈ {r : ℝ | 0 < r ∧ r ^ 2 * Tq f2 f3 f4 q.1 q.2 < 1} from hr),
            indicator_of_mem (show (r, q) ∈ Sset f2 f3 f4 from
              ⟨hr.1, hq.1, hq.2.1, hq.2.2, hr.2⟩)]
        · rw [indicator_of_notMem
            (show r ∉ {r : ℝ | 0 < r ∧ r ^ 2 * Tq f2 f3 f4 q.1 q.2 < 1} from hr),
            indicator_of_notMem (show (r, q) ∉ Sset f2 f3 f4 from
              fun h => hr ⟨h.1, h.2.2.2.2⟩)]
      rw [e, lintegral_indicator measurableSet_Ioo,
        lintegral_radial hc (by positivity)]
      congr 1
      simp only [hg]
      rw [div_pow, one_pow, zpow_neg, zpow_ofNat]
      try ring
    · rw [indicator_of_notMem (show q ∉ {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1 ∧ q.1 ≤ 1} from hq)]
      have e : (fun r => (Sset f2 f3 f4).indicator (fun p => ENNReal.ofReal (c * p.1 ^ 2)) (r, q)) =
          fun _ => 0 := by
        funext r
        exact indicator_of_notMem (fun h => hq ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩) _
      rw [e, lintegral_zero]
  -- then in `v`, then in `u`
  have step3 : ∀ u : ℝ, ∫⁻ v, {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1 ∧ q.1 ≤ 1}.indicator
      (fun q => ENNReal.ofReal (c / 3 * g q.1 q.2)) (u, v) =
      (Icc (0 : ℝ) 1).indicator (fun u => ENNReal.ofReal (∫ v in (0 : ℝ)..u, c / 3 * g u v)) u := by
    intro u
    by_cases hu : u ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hu]
      have e : (fun v => {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1 ∧ q.1 ≤ 1}.indicator
          (fun q => ENNReal.ofReal (c / 3 * g q.1 q.2)) (u, v)) =
          (Icc 0 u).indicator fun v => ENNReal.ofReal (c / 3 * g u v) := by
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
      · exact (continuous_const.mul
          (hgc.comp (Continuous.prodMk_right u))).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
      · filter_upwards with v
        exact mul_nonneg (by positivity) (hg0 u v)
    · rw [indicator_of_notMem hu]
      have e : (fun v => {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1 ∧ q.1 ≤ 1}.indicator
          (fun q => ENNReal.ofReal (c / 3 * g q.1 q.2)) (u, v)) = fun _ => 0 := by
        funext v
        exact indicator_of_notMem (fun h => hu ⟨h.1.trans h.2.1, h.2.2⟩) _
      rw [e, lintegral_zero]
  have hF : Continuous fun u : ℝ => ∫ v in (0 : ℝ)..u, c / 3 * g u v := by
    have h := intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume) (a₀ := 0)
      (f := fun u v =>
          c / 3 * g u v) (show Continuous (Function.uncurry fun u v => c / 3 * g u v) from
        continuous_const.mul hgc)
    exact h.comp (continuous_id.prodMk continuous_id)
  have hF0 : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ ∫ v in (0 : ℝ)..u, c / 3 * g u v := fun u hu =>
    intervalIntegral.integral_nonneg hu.1 fun v _ => mul_nonneg (by positivity) (hg0 u v)
  rw [step1, show (volume : Measure (ℝ × ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl,
    lintegral_prod_symm _ hmeas.aemeasurable]
  simp_rw [step2]
  rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl,
    lintegral_prod _ ((Measurable.ennreal_ofReal (by fun_prop)).indicator ?_).aemeasurable]
  · simp_rw [step3]
    rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      unfold Etri
      rw [← intervalIntegral.integral_const_mul]
      have e : ∀ u : ℝ, ∫ v in (0 : ℝ)..u, c / 3 * g u v = c / 3 * ∫ v in (0 : ℝ)..u, g u v :=
        fun u => intervalIntegral.integral_const_mul _ _
      simp_rw [e, intervalIntegral.integral_const_mul]
      ring
    · exact hF.integrableOn_Icc
    · exact (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hF0)
  · refine (measurableSet_le measurable_const measurable_snd).inter ?_
    exact (measurableSet_le measurable_snd measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)

end

end D4Packing.Voronoi
