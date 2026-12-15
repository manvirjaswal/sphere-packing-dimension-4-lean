/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Consequences
import D4Packing.Density.DensityBound

/-!
# Corollary 2.10, and the bound of Theorem 1.1 from it

A finite set `Y` of centers with mutual distances at least `2` is repeated by a cubic lattice whose
translates of `Y` are at least `3` apart. Summing the inequality at one site over the sites of `Y`
(the proof of (1.2), without the bound `Σ_p vol Z_p ≤ V`) bounds `Σ_{p∈Y} vol Z_p` from below; in
the repetition the weighted count of `p ∈ Y` is `W_Y(p)`, since `K₁` vanishes beyond `2.64 < 3`. The
cells `Z_p` lie in the closed balls of radius `√2` about the points of `Y` and meet in null sets, so
their total volume is at most the volume of `U = ⋃_{p∈Y} B(p, √2)`. This is Corollary 2.10. The
upper density bound of Theorem 1.1 follows as in the paper's proof of Theorem 1.1: the centers
within `R + 1` of the origin give a set `U` inside the ball of radius `R + 1 + √2`.
-/

namespace D4Packing.PackingBounds

open Finset MeasureTheory Metric Real Filter Topology D4Packing.CellBounds

noncomputable section

/-! ### The inequality at one site, summed over a period -/

/-- The inequality at one site, summed over the sites of a period, with the flag terms bounded by
Theorem 2.4 as in the proof of (1.2), but without the bound `Σ_p vol Z_p ≤ V`:
`(1179/100)·m − (379/2400)·Σ_p W(p) ≤ Σ_p vol Z_p`. -/
theorem sum_volume_Zcell_ge (hsites : LemSites) (h24 : ThmFlags) (D : PeriodicSet) :
    (1179 / 100 : ℝ) * D.P.card - 379 / 2400 * ∑ p ∈ D.P, Wcount D.X p ≤
      ∑ p ∈ D.P, volume.real (Voronoi.Zcell D.X p) := by
  have hloc : ∀ p ∈ D.P, Acst - (Acst - 8) / 24 * Wcount D.X p +
      (∑' a : Voronoi.OrdAll D.X p, Voronoi.gW D.X a.2.1) / 24 ≤
        volume.real (Voronoi.Zcell D.X p) := by
    intro p hp
    have := Voronoi.finite_OrdAll D.sep p
    have := Fintype.ofFinite (Voronoi.OrdAll D.X p)
    rw [tsum_fintype]
    exact Voronoi.local_ineq hsites D (D.P_sub p hp)
  have hG : 0 ≤ ∑ p ∈ D.P, ∑' a : Voronoi.OrdAll D.X p, Voronoi.gW D.X a.2.1 := by
    rw [Voronoi.sum_P_tsum_OrdAll]
    exact Finset.sum_nonneg fun k _ => Voronoi.tsum_OrdP_nonneg hsites h24 D k
  have hsum := Finset.sum_le_sum hloc
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_div] at hsum
  unfold Acst at hsum
  have e : (1179 / 100 - 8 : ℝ) / 24 = 379 / 2400 := by norm_num
  rw [e] at hsum
  linarith

/-! ### The repetition of a finite set -/

section Repeat

/-- A bound `L` on the coordinate differences is also a bound `L + 1`. -/
theorem box_succ (Y : Finset E4) {L : ℝ} (hbox : ∀ p ∈ Y, ∀ p' ∈ Y, ∀ j, |p j - p' j| ≤ L) :
    ∀ p ∈ Y, ∀ p' ∈ Y, ∀ j, |p j - p' j| ≤ L + 1 :=
  fun p hp p' hp' j => (hbox p hp p' hp' j).trans (by linarith)

/-- The repetition `Y + (L+3)ℤ⁴` of a finite set `Y` with mutual distances at least `2` and
coordinate differences at most `L`, as a periodic packing set whose sites in a period are the points
of `Y`. -/
def repD (Y : Finset E4) {L : ℝ} (hL : 0 < L) (hsep : ∀ p ∈ Y, ∀ p' ∈ Y, p ≠ p' → 2 ≤ dist p p')
    (hbox : ∀ p ∈ Y, ∀ p' ∈ Y, ∀ j, |p j - p' j| ≤ L) : PeriodicSet :=
  { X := repeatSet Y (cubeLat (L + 1 + 2) (by linarith))
    sep := repeat_sep (L := L + 1) (by linarith) hsep (box_succ Y hbox)
    Λ := cubeLat (L + 1 + 2) (by linarith)
    disc := inferInstance
    zlat := inferInstance
    inv := by
      rintro x ⟨p, hp, hx⟩ v hv
      refine ⟨p, hp, ?_⟩
      have : x + v - p = (x - p) + v := by abel
      rw [this]; exact Submodule.add_mem _ hx hv
    P := Y
    P_sub := fun p hp => ⟨p, hp, by simp⟩
    P_rep := by
      rintro x ⟨p, hp, hx⟩
      refine ⟨p, ⟨hp, hx⟩, ?_⟩
      rintro p' ⟨hp', hx'⟩
      apply rep_unique (by linarith : (0 : ℝ) < L + 1) (box_succ Y hbox) hp' hp
      have : p' - p = (x - p) - (x - p') := by abel
      rw [this]; exact Submodule.sub_mem _ hx hx' }

variable (Y : Finset E4) {L : ℝ} (hL : 0 < L) (hsep : ∀ p ∈ Y, ∀ p' ∈ Y, p ≠ p' → 2 ≤ dist p p')
  (hbox : ∀ p ∈ Y, ∀ p' ∈ Y, ∀ j, |p j - p' j| ≤ L)

theorem repD_P : (repD Y hL hsep hbox).P = Y := rfl

/-- A point of the repetition outside `Y` is at distance at least `3` from every point of `Y`. -/
theorem repD_far {p x : E4} (hp : p ∈ Y) (hx : x ∈ (repD Y hL hsep hbox).X) (hxY : x ∉ Y) :
    3 ≤ dist p x := by
  obtain ⟨p', hp', hμ⟩ := hx
  have hμ0 : x - p' ≠ 0 := fun h => hxY (by rw [sub_eq_zero.mp h]; exact hp')
  obtain ⟨j, hj⟩ := lat_big (by linarith : (0 : ℝ) < L + 1) hμ hμ0
  have hb := hbox p hp p' hp' j
  have hc := coord_le_dist p x j
  have e : (x - p') j = x j - p' j := by simp
  rw [e] at hj
  have h3 : 3 ≤ |p j - x j| := by
    have := abs_sub_abs_le_abs_sub (x j - p' j) (p j - p' j)
    have e2 : x j - p' j - (p j - p' j) = -(p j - x j) := by ring
    rw [e2, abs_neg] at this
    linarith
  linarith

/-- In the repetition, the weighted count of a point `p` of `Y` is
`W_Y(p) = Σ_{p'∈Y∖{p}} K₁(|p − p'|)`. -/
theorem Wcount_repD {p : E4} (hp : p ∈ Y) :
    Wcount (repD Y hL hsep hbox).X p = ∑ p' ∈ Y.erase p, K1 (dist p p') := by
  classical
  have hYX : ∀ q ∈ Y, q ∈ (repD Y hL hsep hbox).X := (repD Y hL hsep hbox).P_sub
  unfold Wcount
  rw [tsum_subtype ((repD Y hL hsep hbox).X \ {p}) (fun y => K1 (dist p y)),
    tsum_eq_sum (s := Y.erase p)]
  · refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨hqp, hqY⟩ := Finset.mem_erase.1 hq
    rw [Set.indicator_of_mem (show q ∈ (repD Y hL hsep hbox).X \ {p} from
      ⟨hYX q hqY, fun h => hqp (Set.mem_singleton_iff.1 h)⟩)]
  · intro y hy
    by_cases hyX : y ∈ (repD Y hL hsep hbox).X \ {p}
    · rw [Set.indicator_of_mem hyX]
      have hyp : y ≠ p := fun h => hyX.2 (Set.mem_singleton_iff.2 h)
      have hyY : y ∉ Y := fun h => hy (Finset.mem_erase.2 ⟨hyp, h⟩)
      have := repD_far Y hL hsep hbox hp hyX.1 hyY
      exact K1_eq_zero_of_ge (by linarith)
    · exact Set.indicator_of_notMem hyX _

end Repeat

/-! ### The cells against the union of the balls -/

/-- For a finite set `Y` of sites of `X`, the truncated cells `Z_p` (`p ∈ Y`) lie in the closed
balls `B̄(p, √2)` and meet in null sets, so their total volume is at most the volume of the union of
the open balls `B(p, √2)`. -/
theorem sum_volume_Zcell_le_union {X : Set E4} (Y : Finset E4) (hYX : ∀ p ∈ Y, p ∈ X) :
    ∑ p ∈ Y, volume.real (Voronoi.Zcell X p) ≤ volume.real (⋃ p ∈ Y, ball p √2) := by
  have hmeas : ∀ p ∈ Y, NullMeasurableSet (Voronoi.Zcell X p) volume := fun p _ =>
    ((Voronoi.isClosed_voronoiCell X p).inter isClosed_closedBall).measurableSet.nullMeasurableSet
  have hdisj :
      Set.Pairwise (↑Y) (Function.onFun (AEDisjoint volume) fun p => Voronoi.Zcell X p) := by
    intro p hp q hq hpq
    exact (Voronoi.aedisjoint_voronoiCell volume (hYX p hp) (hYX q hq) hpq).mono
      Set.inter_subset_left
      Set.inter_subset_left
  have hfin : ∀ p ∈ Y, volume (Voronoi.Zcell X p) ≠ ⊤ := fun p _ =>
    ((measure_mono Set.inter_subset_right).trans_lt measure_closedBall_lt_top).ne
  rw [← measureReal_biUnion_finset₀ hdisj hmeas hfin]
  have hUfin : volume (⋃ p ∈ Y, ball p √2) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun p _ => measure_ball_lt_top.ne)
      (measure_biUnion_finset_le Y _)
  simp only [measureReal_def]
  refine ENNReal.toReal_mono hUfin (measure_mono_ae ?_)
  rw [ae_le_set]
  refine measure_mono_null (t := ⋃ p ∈ Y, sphere p √2) ?_ ?_
  · rintro z ⟨hzZ, hzU⟩
    obtain ⟨p, hp, hzp⟩ := Set.mem_iUnion₂.1 hzZ
    refine Set.mem_iUnion₂.2 ⟨p, hp, ?_⟩
    have h1 : dist z p ≤ √2 := mem_closedBall.1 hzp.2
    have h2 : ¬ dist z p < √2 := fun h => hzU (Set.mem_iUnion₂.2 ⟨p, hp, mem_ball.2 h⟩)
    exact mem_sphere.2 (le_antisymm h1 (not_lt.1 h2))
  · refine nonpos_iff_eq_zero.1 ((measure_biUnion_finset_le Y _).trans ?_)
    simp only [Measure.addHaar_sphere, Finset.sum_const_zero, le_refl]

/-! ### Corollary 2.10 -/

/-- **Corollary 2.10.** Let `Y ⊂ ℝ⁴` be finite, with mutual distances at least `2`, and
`U = ⋃_{p∈Y} B(p, √2)`. Then `vol U ≥ 8|Y|`; more precisely
`vol U ≥ 8|Y| + (379/2400) Σ_{p∈Y} (24 − W_Y(p))` with `W_Y(p) = Σ_{p'∈Y∖{p}} K₁(|p − p'|)`; and
every term of the sum is nonnegative. (The paper also assumes `Y` nonempty; the proof does not
need it.) Hypotheses: the scalar certificate test `Scalar.Ineq25Check` (for Theorem 2.4) and
Theorem 1.4. -/
theorem cor_union (h5 : Scalar.Ineq25Check) (h14 : ThmCount) (Y : Finset E4)
    (hsep : ∀ p ∈ Y, ∀ p' ∈ Y, p ≠ p' → 2 ≤ dist p p') :
    8 * (Y.card : ℝ) ≤ volume.real (⋃ p ∈ Y, ball p √2) ∧
      8 * (Y.card : ℝ) + 379 / 2400 * ∑ p ∈ Y, (24 - ∑ p' ∈ Y.erase p, K1 (dist p p')) ≤
        volume.real (⋃ p ∈ Y, ball p √2) ∧
      ∀ p ∈ Y, 0 ≤ 24 - ∑ p' ∈ Y.erase p, K1 (dist p p') := by
  classical
  have hM : ∀ p ∈ Y, ‖p‖ ≤ ∑ q ∈ Y, ‖q‖ := fun p hp =>
    Finset.single_le_sum (f := fun q => ‖q‖) (fun q _ => norm_nonneg q) hp
  have hM0 : 0 ≤ ∑ q ∈ Y, ‖q‖ := Finset.sum_nonneg fun q _ => norm_nonneg q
  have hbox : ∀ p ∈ Y, ∀ p' ∈ Y, ∀ j, |p j - p' j| ≤ 2 * ∑ q ∈ Y, ‖q‖ + 1 := by
    intro p hp p' hp' j
    have h1 := coord_le_dist p p' j
    have h2 : dist p p' ≤ ‖p‖ + ‖p'‖ := by rw [dist_eq_norm]; exact norm_sub_le p p'
    linarith [hM p hp, hM p' hp']
  have hL : (0 : ℝ) < 2 * ∑ q ∈ Y, ‖q‖ + 1 := by linarith
  have h1 := sum_volume_Zcell_ge VolumeBound.lem_sites (Scalar.thm_flags_of_check h5)
    (repD Y hL hsep hbox)
  have h2 := sum_volume_Zcell_le_union (X := (repD Y hL hsep hbox).X) Y (repD Y hL hsep hbox).P_sub
  have hW : ∀ p ∈ Y, Wcount (repD Y hL hsep hbox).X p = ∑ p' ∈ Y.erase p, K1 (dist p p') :=
    fun p hp => Wcount_repD Y hL hsep hbox hp
  have hW24 : ∀ p ∈ Y, ∑ p' ∈ Y.erase p, K1 (dist p p') ≤ 24 := by
    intro p hp
    rw [← hW p hp]
    exact Wcount_le h14 (repD Y hL hsep hbox).sep ((repD Y hL hsep hbox).P_sub p hp)
  rw [repD_P, Finset.sum_congr rfl hW] at h1
  have hmain : 8 * (Y.card : ℝ) + 379 / 2400 * ∑ p ∈ Y, (24 - ∑ p' ∈ Y.erase p, K1 (dist p p')) ≤
      volume.real (⋃ p ∈ Y, ball p √2) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    linarith
  have hnn : ∀ p ∈ Y, 0 ≤ 24 - ∑ p' ∈ Y.erase p, K1 (dist p p') := fun p hp =>
    sub_nonneg.2 (hW24 p hp)
  have hS : 0 ≤ 379 / 2400 * ∑ p ∈ Y, (24 - ∑ p' ∈ Y.erase p, K1 (dist p p')) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg hnn)
  exact ⟨by linarith, hmain, hnn⟩

/-! ### Theorem 1.1, the upper bound, from Corollary 2.10 -/

/-- The finite density at radius `R > 0` of a packing of unit balls is at most
`(π²/16)(1 + (1 + √2)/R)⁴`: by Corollary 2.10 for the centers within `R + 1` of the origin, whose
set `U` lies in the ball of radius `R + 1 + √2`. -/
theorem finiteDensity_le_union (h5 : Scalar.Ineq25Check) (h14 : ThmCount) (S : SpherePacking 4)
    (h2 : S.separation = 2) {R : ℝ} (hR : 0 < R) :
    S.finiteDensity R ≤ ENNReal.ofReal (π ^ 2 / 16 * (1 + (1 + √2) / R) ^ 4) := by
  classical
  have hk := κ4_pos
  have hR1 : 0 ≤ R + 1 + √2 := by have := Real.sqrt_nonneg 2; linarith
  have hsep := packing_sep S h2
  have hfin := sep_inter_ball_finite hsep (R + 1)
  set T := hfin.toFinset
  have hT : ∀ x ∈ T, x ∈ S.centers := fun x hx => ((Set.Finite.mem_toFinset hfin).mp hx).1
  have hTn : ∀ x ∈ T, ‖x‖ ≤ R + 1 := fun x hx => by
    have := ((Set.Finite.mem_toFinset hfin).mp hx).2
    rwa [mem_closedBall, dist_zero_right] at this
  have hTsep : ∀ p ∈ T, ∀ p' ∈ T, p ≠ p' → 2 ≤ dist p p' := fun p hp p' hp' h =>
    hsep p (hT p hp) p' (hT p' hp') h
  -- the union `U` for `T` lies in the ball of radius `R + 1 + √2`
  have hU : volume.real (⋃ p ∈ T, ball p √2) ≤ (R + 1 + √2) ^ 4 * κ4 := by
    have hsub : (⋃ p ∈ T, ball p √2) ⊆ ball (0 : E4) (R + 1 + √2) := by
      intro z hz
      obtain ⟨p, hp, hzp⟩ := Set.mem_iUnion₂.1 hz
      rw [mem_ball, dist_zero_right]
      have hpn := hTn p hp
      rw [mem_ball, dist_eq_norm] at hzp
      calc ‖z‖ = ‖(z - p) + p‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - p‖ + ‖p‖ := norm_add_le _ _
        _ < R + 1 + √2 := by linarith
    have hball : volume (ball (0 : E4) (R + 1 + √2)) = ENNReal.ofReal ((R + 1 + √2) ^ 4 * κ4) := by
      rw [vol_ball, ← ENNReal.ofReal_pow hR1, ← ENNReal.ofReal_mul (pow_nonneg hR1 4)]
    calc volume.real (⋃ p ∈ T, ball p √2) ≤ volume.real (ball (0 : E4) (R + 1 + √2)) :=
          measureReal_mono hsub (by rw [hball]; exact ENNReal.ofReal_ne_top)
      _ = (R + 1 + √2) ^ 4 * κ4 := by
          rw [measureReal_def, hball, ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hR1 4) hk.le)]
  have hcard : 8 * (T.card : ℝ) ≤ (R + 1 + √2) ^ 4 * κ4 := (cor_union h5 h14 T hTsep).1.trans hU
  -- the balls that meet `B(0, R)` have their centers in `T`
  have hcover : S.balls ∩ ball 0 R ⊆ ⋃ x ∈ T, ball x 1 := by
    rintro z ⟨hz, hzR⟩
    simp only [SpherePacking.balls, Set.mem_iUnion, h2] at hz
    obtain ⟨⟨x, hx⟩, hzx⟩ := hz
    simp only [Set.mem_iUnion]
    refine ⟨x, (Set.Finite.mem_toFinset hfin).mpr ⟨hx, ?_⟩, by simpa using hzx⟩
    rw [mem_closedBall, dist_zero_right]
    rw [mem_ball] at hzx hzR
    rw [dist_zero_right] at hzR
    have : ‖x‖ ≤ ‖z‖ + dist z x := by
      rw [dist_eq_norm]
      calc ‖x‖ = ‖z - (z - x)‖ := by rw [show z - (z - x) = x by abel]
        _ ≤ ‖z‖ + ‖z - x‖ := norm_sub_le _ _
    norm_num at hzx
    linarith
  have hvol : volume (S.balls ∩ ball 0 R) ≤ ENNReal.ofReal ((T.card : ℝ) * κ4) := by
    calc volume (S.balls ∩ ball 0 R) ≤ volume (⋃ x ∈ T, ball x 1) := measure_mono hcover
      _ ≤ ∑ x ∈ T, volume (ball x 1) := measure_biUnion_finset_le T _
      _ = ENNReal.ofReal ((T.card : ℝ) * κ4) := by
          simp_rw [vol_ball]; rw [sum_const, nsmul_eq_mul]
          rw [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast]
  unfold SpherePacking.finiteDensity
  rw [vol_ball, ← ENNReal.ofReal_pow hR.le, ← ENNReal.ofReal_mul (by positivity)]
  calc volume (S.balls ∩ ball 0 R) / ENNReal.ofReal (R ^ 4 * κ4)
      ≤ ENNReal.ofReal ((T.card : ℝ) * κ4) / ENNReal.ofReal (R ^ 4 * κ4) := by gcongr
    _ = ENNReal.ofReal ((T.card : ℝ) * κ4 / (R ^ 4 * κ4)) := by
        rw [ENNReal.ofReal_div_of_pos (by positivity)]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hRR : (1 + (1 + √2) / R) ^ 4 * R ^ 4 = (R + 1 + √2) ^ 4 := by
          rw [← mul_pow, add_mul, one_mul, div_mul_cancel₀ _ hR.ne']
          ring
        have hpi : π ^ 2 / 16 = κ4 / 8 := by rw [κ4_eq]; ring
        rw [div_le_iff₀ (by positivity), hpi]
        calc (T.card : ℝ) * κ4 = κ4 / 8 * (8 * T.card) := by ring
          _ ≤ κ4 / 8 * ((R + 1 + √2) ^ 4 * κ4) := by gcongr
          _ = κ4 / 8 * (1 + (1 + √2) / R) ^ 4 * (R ^ 4 * κ4) := by rw [← hRR]; ring

/-- **Theorem 1.1, the upper bound,** from Corollary 2.10, as in the paper's proof of Theorem 1.1:
every packing of unit balls in `ℝ⁴` has upper density at most `π²/16`. Hypotheses: the scalar
certificate test `Scalar.Ineq25Check` (for Theorem 2.4) and Theorem 1.4. -/
theorem density_le_union (h5 : Scalar.Ineq25Check) (h14 : ThmCount) : DensityBound := by
  intro S h2
  have ht : Tendsto (fun R : ℝ => π ^ 2 / 16 * (1 + (1 + √2) / R) ^ 4) atTop (𝓝 (π ^ 2 / 16)) := by
    have h0 : Tendsto (fun R : ℝ => (1 + √2) / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).add h0).pow 4).const_mul (π ^ 2 / 16)
    simp only [add_zero, one_pow, mul_one] at h1
    exact h1
  unfold SpherePacking.density
  calc limsup S.finiteDensity atTop
      ≤ limsup (fun R : ℝ => ENNReal.ofReal (π ^ 2 / 16 * (1 + (1 + √2) / R) ^ 4)) atTop := by
        apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
        filter_upwards [eventually_gt_atTop 0] with R hR
        exact finiteDensity_le_union h5 h14 S h2 hR
    _ = ENNReal.ofReal (π ^ 2 / 16) := (ENNReal.tendsto_ofReal ht).limsup_eq

end

end D4Packing.PackingBounds
