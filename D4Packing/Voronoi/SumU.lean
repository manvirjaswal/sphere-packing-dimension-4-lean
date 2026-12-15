/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Voronoi.SumTrans

/-!
# The volume of `U_p`

In the proof of (1.2), the volume of `U_p` is `2π²` times the fraction of directions at `p` that
enter it, because the ball of radius `√2` has volume `2π²`. Translated to the origin, `U_p` is `√2`
times the cone of its directions cut by the open unit ball, up to the point `0` and the sphere of
radius `√2`; so its volume is `(√2)⁴ = 4` times that of the cut cone, which is `π²/2` times the
fraction of directions. No hypothesis.
-/

open scoped Pointwise

namespace D4Packing.Voronoi

open MeasureTheory Set Metric Real D4Packing.CellBounds D4Packing.PackingBounds

noncomputable section

/-- The volume of `U_p` is `2π²` times the fraction of directions at `p` that enter it, as in the
proof of (1.2). -/
theorem volume_Uset (X : Set E4) (p : E4) :
    volume.real (Uset X p) = 2 * π ^ 2 * dirFrac p (Uset X p) := by
  set U := Uset X p with hUdef
  set S := dirCone p U ∩ ball (0 : E4) 1 with hSdef
  have hs2 : (0 : ℝ) < √2 := by positivity
  have memA : ∀ y, y ∈ (-p) +ᵥ U ↔ ∃ u ∈ Udirs X p, ∃ t ∈ Icc (0 : ℝ) √2, y = t • u := by
    intro y
    rw [mem_vadd_set]
    constructor
    · rintro ⟨z, ⟨u, hu, t, ht, rfl⟩, rfl⟩
      exact ⟨u, hu, t, ht, by rw [vadd_eq_add]; abel⟩
    · rintro ⟨u, hu, t, ht, rfl⟩
      exact ⟨p + t • u, ⟨u, hu, t, ht, rfl⟩, by rw [vadd_eq_add]; abel⟩
  have h1 : ((-p) +ᵥ U) \ (√2 • S) ⊆ {0} ∪ sphere 0 √2 := by
    rintro y ⟨hyA, hyB⟩
    obtain ⟨u, hu, t, ⟨ht0, ht2⟩, rfl⟩ := (memA y).1 hyA
    rcases ht0.eq_or_lt with h0 | h0
    · left
      rw [← h0, zero_smul]
      rfl
    rcases ht2.eq_or_lt with h2 | h2
    · right
      rw [mem_sphere_zero_iff_norm, h2, norm_smul, hu.1, mul_one, Real.norm_of_nonneg hs2.le]
    · exfalso
      apply hyB
      have e : √2 * (t / √2) = t := by field_simp
      refine ⟨(t / √2) • u, ⟨⟨√2, hs2, ?_⟩, ?_⟩, ?_⟩
      · rw [smul_smul, e]
        exact ⟨u, hu, t, ⟨h0.le, ht2⟩, rfl⟩
      · rw [mem_ball_zero_iff, norm_smul, hu.1, mul_one, Real.norm_of_nonneg (by positivity),
          div_lt_one hs2]
        exact h2
      · show √2 • (t / √2) • u = t • u
        rw [smul_smul, e]
  have h2 : (√2 • S) \ ((-p) +ᵥ U) ⊆ {0} := by
    rintro y ⟨⟨v, ⟨⟨s, hs, hsU⟩, hv1⟩, rfl⟩, hyA⟩
    exfalso
    apply hyA
    obtain ⟨u, hu, t, ⟨ht0, ht2⟩, he⟩ := hsU
    have he' : s • v = t • u := add_left_cancel he
    have hn : s * ‖v‖ = t := by
      have := congrArg norm he'
      rwa [norm_smul, norm_smul, hu.1, mul_one, Real.norm_of_nonneg hs.le,
        Real.norm_of_nonneg ht0] at this
    have hv : v = ‖v‖ • u := by
      have : s • v = s • (‖v‖ • u) := by rw [he', smul_smul, hn]
      exact smul_right_injective E4 hs.ne' this
    have hvn : ‖v‖ < 1 := mem_ball_zero_iff.1 hv1
    rw [memA]
    refine ⟨u, hu, √2 * ‖v‖, ⟨by positivity, ?_⟩, ?_⟩
    · nlinarith [norm_nonneg v]
    · show √2 • v = (√2 * ‖v‖) • u
      calc √2 • v = √2 • (‖v‖ • u) := by rw [← hv]
        _ = (√2 * ‖v‖) • u := by rw [smul_smul]
  have hae : ((-p) +ᵥ U) =ᵐ[volume] (√2 • S) := by
    rw [ae_eq_set]
    constructor
    · exact measure_mono_null h1 (measure_union_null (measure_singleton 0)
        (Measure.addHaar_sphere volume 0 √2))
    · exact measure_mono_null h2 (measure_singleton 0)
  have hfin : Module.finrank ℝ E4 = 4 := finrank_euclideanSpace_fin
  have h4 : |√2 ^ 4| = 4 := by
    rw [abs_of_pos
        (by positivity), show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  have hvol : volume U = 4 * volume S := by
    rw [← measure_vadd volume (-p) U, measure_congr hae, Measure.addHaar_smul, hfin, h4]
    norm_num
  have hS : volume S ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  unfold dirFrac
  rw [← hSdef, measureReal_def, hvol, ENNReal.toReal_mul, measureReal_def, measureReal_def,
    volume_ball_E4, ENNReal.toReal_ofReal (by positivity)]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have h4r : (4 : ENNReal).toReal = 4 := by norm_num
  rw [h4r]
  field_simp
  ring

end

end D4Packing.Voronoi
