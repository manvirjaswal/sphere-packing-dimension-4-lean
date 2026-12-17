/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Voronoi.SitesGeo

/-!
# The volume `Ξ` of Lemma 2.3 for two and three sites: the integrals

The volume of a piece of an order of two or three sites, computed from its profile by
`volume_of_profile`, comes down to two integrals, with no hypothesis:
`∫_c ∫_{0 < r, r h ≤ ρ c ≤ ρ h} r² = h ρ³/12` and
`∫_{c₁, c₂} ∫_{0 < r, r f₂ ≤ ρ c₂, c₂ h ≤ f₂ c₁ ≤ f₂ h} r = h f₂ ρ²/24`.
-/

namespace D4Packing.Voronoi

open MeasureTheory Metric Set Real D4Packing.CellBounds D4Packing.PackingBounds

noncomputable section

theorem lintegral_pow_Icc (n : ℕ) {K R : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R) :
    ∫⁻ c in Icc 0 R, ENNReal.ofReal (K * c ^ n) = ENNReal.ofReal (K * R ^ (n + 1) / (n + 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR,
      intervalIntegral.integral_const_mul, integral_pow]
    simp
    ring
  · exact (by fun_prop : Continuous fun c : ℝ => K * c ^ n).integrableOn_Icc
  · exact (ae_restrict_iff' measurableSet_Icc).2
      (Filter.Eventually.of_forall fun c hc => mul_nonneg hK (pow_nonneg hc.1 n))

theorem lintegral_pow_Ioc (n : ℕ) {K R : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R) :
    ∫⁻ c in Ioc 0 R, ENNReal.ofReal (K * c ^ n) = ENNReal.ofReal (K * R ^ (n + 1) / (n + 1)) := by
  rw [setLIntegral_congr Ioc_ae_eq_Icc, lintegral_pow_Icc n hK hR]

/-- The profile of the piece of an order of two sites, in coordinates `(c, r)`. -/
def PX1 (h ρ : ℝ) : Set (ℝ × ℝ) := {q | q.2 * h ≤ ρ * q.1 ∧ q.1 ≤ h}

/-- The profile of the piece of an order of three sites, in coordinates `((c₁, c₂), r)`. -/
def PX2 (h f2 ρ : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {q | q.2 * f2 ≤ ρ * q.1.2 ∧ q.1.2 * h ≤ f2 * q.1.1 ∧ q.1.1 ≤ h}

theorem measurableSet_PX1 (h ρ : ℝ) : MeasurableSet (PX1 h ρ) := by
  unfold PX1
  have a : Measurable fun q : ℝ × ℝ => q.2 * h := by fun_prop
  have b : Measurable fun q : ℝ × ℝ => ρ * q.1 := by fun_prop
  exact (measurableSet_le a b).inter (measurableSet_le measurable_fst measurable_const)

theorem measurableSet_PX2 (h f2 ρ : ℝ) : MeasurableSet (PX2 h f2 ρ) := by
  unfold PX2
  have a : Measurable fun q : (ℝ × ℝ) × ℝ => q.2 * f2 := by fun_prop
  have b : Measurable fun q : (ℝ × ℝ) × ℝ => ρ * q.1.2 := by fun_prop
  have a' : Measurable fun q : (ℝ × ℝ) × ℝ => q.1.2 * h := by fun_prop
  have b' : Measurable fun q : (ℝ × ℝ) × ℝ => f2 * q.1.1 := by fun_prop
  have m : Measurable fun q : (ℝ × ℝ) × ℝ => q.1.1 := by fun_prop
  exact (measurableSet_le a b).inter ((measurableSet_le a' b').inter
    (measurableSet_le m measurable_const))

variable {h f2 ρ : ℝ}

theorem lintegral_PX1 (hh : 0 < h) (hρ : 0 < ρ) :
    ∫⁻ c : ℝ, (∫⁻ r in {r : ℝ | 0 < r ∧ (c, r) ∈ PX1 h ρ}, ENNReal.ofReal (r ^ (3 - 1))) =
      ENNReal.ofReal (h * ρ ^ 3 / 12) := by
  have hne : h ≠ 0 := hh.ne'
  have inner : ∀ c : ℝ, ∫⁻ r in {r : ℝ | 0 < r ∧ (c, r) ∈ PX1 h ρ}, ENNReal.ofReal (r ^ (3 - 1)) =
      (Icc 0 h).indicator (fun c => ENNReal.ofReal ((ρ / h) ^ 3 / 3 * c ^ 3)) c := by
    intro c
    by_cases hc : c ∈ Icc 0 h
    · rw [Set.indicator_of_mem hc]
      have e : {r : ℝ | 0 < r ∧ (c, r) ∈ PX1 h ρ} = Ioc 0 (ρ * c / h) := by
        ext r
        simp only [PX1, mem_ofPred_eq, mem_Ioc]
        rw [le_div_iff₀ hh]
        exact ⟨fun h' => ⟨h'.1, h'.2.1⟩, fun h' => ⟨h'.1, h'.2, hc.2⟩⟩
      rw [e]
      have := lintegral_pow_Ioc 2 (K := 1) zero_le_one (by have := hc.1; positivity : 0 ≤ ρ * c / h)
      simp only [one_mul] at this
      rw [show (3 - 1 : ℕ) = 2 from rfl, this]
      congr 1
      push_cast
      ring
    · rw [Set.indicator_of_notMem hc]
      have e : {r : ℝ | 0 < r ∧ (c, r) ∈ PX1 h ρ} = ∅ := by
        ext r
        simp only [PX1, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨hr, h1, h2⟩
        apply hc
        refine ⟨?_, h2⟩
        by_contra hneg
        have : c < 0 := not_le.1 hneg
        nlinarith [mul_pos hr hh]
      rw [e, Measure.restrict_empty, lintegral_zero_measure]
  simp_rw [inner]
  rw [lintegral_indicator measurableSet_Icc, lintegral_pow_Icc 3 (by positivity) hh.le]
  congr 1
  field_simp
  ring

theorem lintegral_PX2 (hh : 0 < h) (h2 : 0 < f2) (hρ : 0 < ρ) :
    ∫⁻ p : ℝ × ℝ, (∫⁻ r in {r : ℝ | 0 < r ∧ (p, r) ∈ PX2 h f2 ρ}, ENNReal.ofReal (r ^ (2 - 1))) =
      ENNReal.ofReal (h * f2 * ρ ^ 2 / 24) := by
  have hne : h ≠ 0 := hh.ne'
  have f2ne : f2 ≠ 0 := h2.ne'
  set S : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ p.2 * h ≤ f2 * p.1 ∧ p.1 ≤ h} with hS
  have hSm : MeasurableSet S := by
    have a' : Measurable fun q : ℝ × ℝ => q.2 * h := by fun_prop
    have b' : Measurable fun q : ℝ × ℝ => f2 * q.1 := by fun_prop
    exact (measurableSet_le measurable_const measurable_snd).inter ((measurableSet_le a' b').inter
      (measurableSet_le measurable_fst measurable_const))
  have inner : ∀ p : ℝ × ℝ, ∫⁻ r in {r : ℝ | 0 < r ∧ (p, r) ∈ PX2 h f2 ρ},
      ENNReal.ofReal (r ^ (2 - 1)) =
      S.indicator (fun p => ENNReal.ofReal ((ρ / f2) ^ 2 / 2 * p.2 ^ 2)) p := by
    intro p
    by_cases hp : p ∈ S
    · rw [Set.indicator_of_mem hp]
      have e : {r : ℝ | 0 < r ∧ (p, r) ∈ PX2 h f2 ρ} = Ioc 0 (ρ * p.2 / f2) := by
        ext r
        simp only [PX2, mem_ofPred_eq, mem_Ioc]
        rw [le_div_iff₀ h2]
        exact ⟨fun h' => ⟨h'.1, h'.2.1⟩, fun h' => ⟨h'.1, h'.2, hp.2.1, hp.2.2⟩⟩
      rw [e]
      have := lintegral_pow_Ioc 1 (K :=
          1) zero_le_one (by have := hp.1; positivity : 0 ≤ ρ * p.2 / f2)
      simp only [one_mul, pow_one] at this
      simp only [show (2 - 1 : ℕ) = 1 from rfl, pow_one]
      rw [this]
      congr 1
      push_cast
      ring
    · rw [Set.indicator_of_notMem hp]
      have e : {r : ℝ | 0 < r ∧ (p, r) ∈ PX2 h f2 ρ} = ∅ := by
        ext r
        simp only [PX2, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨hr, h1, h1', h1''⟩
        apply hp
        refine ⟨?_, h1', h1''⟩
        by_contra hneg
        have : p.2 < 0 := not_le.1 hneg
        nlinarith [mul_pos hr h2]
      rw [e, Measure.restrict_empty, lintegral_zero_measure]
  simp_rw [inner]
  have hmeas : Measurable (S.indicator fun p : ℝ × ℝ =>
      ENNReal.ofReal ((ρ / f2) ^ 2 / 2 * p.2 ^ 2)) :=
    (Measurable.ennreal_ofReal (by fun_prop)).indicator hSm
  rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl,
    lintegral_prod _ hmeas.aemeasurable]
  have inner2 : ∀ c0 : ℝ, ∫⁻ c1, S.indicator (fun p : ℝ × ℝ =>
      ENNReal.ofReal ((ρ / f2) ^ 2 / 2 * p.2 ^ 2)) (c0, c1) =
      (Icc 0 h).indicator (fun c0 => ENNReal.ofReal ((ρ / f2) ^ 2 / 2 * (f2 / h) ^ 3 / 3 * c0 ^ 3))
        c0 := by
    intro c0
    have hsl : MeasurableSet {c1 : ℝ | (c0, c1) ∈ S} :=
      hSm.preimage (measurable_const.prodMk measurable_id)
    have e1 : (fun c1 => S.indicator (fun p : ℝ × ℝ =>
        ENNReal.ofReal ((ρ / f2) ^ 2 / 2 * p.2 ^ 2)) (c0, c1)) =
        {c1 : ℝ | (c0, c1) ∈ S}.indicator (fun c1 =>
            ENNReal.ofReal ((ρ / f2) ^ 2 / 2 * c1 ^ 2)) := by
      funext c1
      by_cases hc : (c0, c1) ∈ S
      · rw [Set.indicator_of_mem hc,
          Set.indicator_of_mem (show c1 ∈ {c1 : ℝ | (c0, c1) ∈ S} from hc)]
      · rw [Set.indicator_of_notMem hc,
          Set.indicator_of_notMem (show c1 ∉ {c1 : ℝ | (c0, c1) ∈ S} from hc)]
    rw [e1, lintegral_indicator hsl]
    by_cases hc : c0 ∈ Icc 0 h
    · rw [Set.indicator_of_mem hc]
      have e : {c1 : ℝ | (c0, c1) ∈ S} = Icc 0 (f2 * c0 / h) := by
        ext c1
        simp only [hS, mem_ofPred_eq, mem_Icc]
        rw [le_div_iff₀ hh]
        exact ⟨fun h' => ⟨h'.1, h'.2.1⟩, fun h' => ⟨h'.1, h'.2, hc.2⟩⟩
      rw [e, lintegral_pow_Icc 2 (by positivity) (by have := hc.1; positivity)]
      congr 1
      push_cast
      ring
    · rw [Set.indicator_of_notMem hc]
      have e : {c1 : ℝ | (c0, c1) ∈ S} = ∅ := by
        ext c1
        simp only [hS, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨h0, h1, h1'⟩
        apply hc
        refine ⟨?_, h1'⟩
        by_contra hneg
        have : c0 < 0 := not_le.1 hneg
        nlinarith [mul_pos h2 hh]
      rw [e, Measure.restrict_empty, lintegral_zero_measure]
  simp_rw [inner2]
  rw [lintegral_indicator measurableSet_Icc, lintegral_pow_Icc 3 (by positivity) hh.le]
  congr 1
  field_simp
  ring

end

end D4Packing.Voronoi
