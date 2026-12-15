/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Lattice.D4
import D4Packing.Density.DensityBound

/-!
# The density of `√2D₄`

The lattice packing `√2D₄`, with centers `D4set` and minimal distance `2`, has density
`(π²/2)/8 = π²/16`, the attainment in Theorem 1.1. The lattice points in `B(0, n)` number
`N(n) = vol B(0, 1) n⁴/8 + o(n⁴)` by the lattice-point count of Mathlib, and the balls inside
`B(0, R)` lie between those about the lattice points in `B(0, R − 1)` and in `B(0, R + 1)`.
-/

namespace D4Packing.PackingBounds

open Finset MeasureTheory Metric ENNReal Real Filter Topology Module Pointwise

/-- The packing of unit balls about the points of `√2D₄`. -/
noncomputable def D4packing : SpherePacking 4 where
  centers := D4set
  separation := 2
  separation_pos := by norm_num
  centers_dist := by
    intro x y hxy
    have hx : (x : E4) ∈ (D4lat : Set E4) := by rw [← D4set_eq]; exact x.2
    have hy : (y : E4) ∈ (D4lat : Set E4) := by rw [← D4set_eq]; exact y.2
    exact D4lat_sep x hx y hy (fun e => hxy (Subtype.ext e))

theorem D4lat_ball_finite (r : ℝ) : ((D4lat : Set E4) ∩ ball 0 r).Finite :=
  (sep_inter_ball_finite D4lat_sep r).subset
    (Set.inter_subset_inter_right _ ball_subset_closedBall)

/-- The number `N(r)` of points of `√2D₄` in the open ball `B(0, r)`. -/
noncomputable def Nr (r : ℝ) : ℕ := (D4lat_ball_finite r).toFinset.card

theorem Nr_mono {r r' : ℝ} (h : r ≤ r') : Nr r ≤ Nr r' := by
  unfold Nr
  apply card_le_card
  intro x hx
  rw [Set.Finite.mem_toFinset] at hx ⊢
  exact ⟨hx.1, ball_subset_ball h hx.2⟩

theorem natCard_eq_Nr {n : ℕ} (hn : 0 < n) :
    Nat.card (ball (0 : E4) 1 ∩ (n : ℝ)⁻¹ • (D4lat : Set E4) : Set E4) = Nr n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e : ball (0 : E4) 1 ∩ (n : ℝ)⁻¹ • (D4lat : Set E4) =
      (fun x : E4 => (n : ℝ)⁻¹ • x) '' ((D4lat : Set E4) ∩ ball 0 n) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_smul_set, Set.mem_image, mem_ball, dist_zero_right]
    constructor
    · rintro ⟨hy, x, hx, rfl⟩
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn'] at hy
      rwa [inv_mul_lt_iff₀ hn', mul_one] at hy
    · rintro ⟨x, ⟨hx, hxn⟩, rfl⟩
      refine ⟨?_, x, hx, rfl⟩
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn', inv_mul_lt_iff₀ hn', mul_one]
      exact hxn
  rw [e, Nat.card_image_of_injective (smul_right_injective E4 (inv_ne_zero hn'.ne'))]
  rw [Nat.card_eq_card_finite_toFinset (D4lat_ball_finite n)]
  rfl

theorem tendsto_Nr : Tendsto (fun n : ℕ => (Nr n : ℝ) / (n : ℝ) ^ 4) atTop (𝓝 (κ4 / 8)) := by
  have h := ZLattice.covolume.tendsto_card_div_pow' D4lat (s := ball (0 : E4) 1)
    isBounded_ball measurableSet_ball
    (by rw [frontier_ball _ one_ne_zero]; exact Measure.addHaar_sphere _ _ _)
  rw [covolume_D4lat, finrank_euclideanSpace_fin] at h
  have hv : volume.real (ball (0 : E4) 1) = κ4 := by
    rw [measureReal_def, vol_ball]; simp [κ4_pos.le]
  rw [hv] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [natCard_eq_Nr hn]

theorem D4_balls_upper (R : ℝ) :
    volume (D4packing.balls ∩ ball 0 R) ≤ ENNReal.ofReal ((Nr (R + 1) : ℝ) * κ4) := by
  set T := (D4lat_ball_finite (R + 1)).toFinset
  have hcover : D4packing.balls ∩ ball 0 R ⊆ ⋃ x ∈ T, ball x 1 := by
    rintro z ⟨hz, hzR⟩
    simp only [SpherePacking.balls, Set.mem_iUnion] at hz
    obtain ⟨⟨x, hx⟩, hzx⟩ := hz
    simp only [Set.mem_iUnion]
    have hx' : x ∈ (D4lat : Set E4) := by
      have : x ∈ D4set := hx
      rwa [D4set_eq] at this
    change z ∈ ball x (2 / 2) at hzx
    norm_num at hzx
    refine ⟨x, (Set.Finite.mem_toFinset _).mpr ⟨hx', ?_⟩, by simpa using hzx⟩
    rw [mem_ball, dist_zero_right]
    rw [mem_ball, dist_zero_right] at hzR
    rw [dist_eq_norm] at hzx
    calc ‖x‖ = ‖z - (z - x)‖ := by rw [show z - (z - x) = x by abel]
      _ ≤ ‖z‖ + ‖z - x‖ := norm_sub_le _ _
      _ < R + 1 := by linarith
  calc volume (D4packing.balls ∩ ball 0 R) ≤ volume (⋃ x ∈ T, ball x 1) := measure_mono hcover
    _ ≤ ∑ x ∈ T, volume (ball x 1) := measure_biUnion_finset_le T _
    _ = ENNReal.ofReal ((Nr (R + 1) : ℝ) * κ4) := by
        simp_rw [vol_ball]; rw [sum_const, nsmul_eq_mul]
        rw [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
        rfl

theorem D4_balls_lower (R : ℝ) :
    ENNReal.ofReal ((Nr (R - 1) : ℝ) * κ4) ≤ volume (D4packing.balls ∩ ball 0 R) := by
  set T := (D4lat_ball_finite (R - 1)).toFinset
  have hsub : (⋃ x ∈ T, ball x 1) ⊆ D4packing.balls ∩ ball 0 R := by
    intro z hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨x, hxT, hzx⟩ := hz
    have hx := (Set.Finite.mem_toFinset _).mp hxT
    refine ⟨?_, ?_⟩
    · simp only [SpherePacking.balls, Set.mem_iUnion]
      have hx' : x ∈ D4set := by rw [D4set_eq]; exact hx.1
      refine ⟨⟨x, hx'⟩, ?_⟩
      change z ∈ ball x (2 / 2)
      norm_num; exact hzx
    · have h1 := hx.2
      rw [mem_ball, dist_zero_right] at h1 ⊢
      rw [mem_ball, dist_eq_norm] at hzx
      calc ‖z‖ = ‖x + (z - x)‖ := by rw [show x + (z - x) = z by abel]
        _ ≤ ‖x‖ + ‖z - x‖ := norm_add_le _ _
        _ < R := by linarith
  have hdisj : Set.PairwiseDisjoint (T : Set E4) (fun x => ball x 1) := by
    intro x hx y hy hxy
    have hx' := ((Set.Finite.mem_toFinset _).mp hx).1
    have hy' := ((Set.Finite.mem_toFinset _).mp hy).1
    apply ball_disjoint_ball
    have := D4lat_sep x hx' y hy' hxy
    linarith
  calc ENNReal.ofReal ((Nr (R - 1) : ℝ) * κ4) = ∑ x ∈ T, volume (ball x 1) := by
        simp_rw [vol_ball]; rw [sum_const, nsmul_eq_mul]
        rw [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
        rfl
    _ = volume (⋃ x ∈ T, ball x 1) :=
        (measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)).symm
    _ ≤ _ := measure_mono hsub

theorem fd_eq_div {R : ℝ} (hR : 0 < R) :
    D4packing.finiteDensity R = volume (D4packing.balls ∩ ball 0
        R) / ENNReal.ofReal (R ^ 4 * κ4) := by
  unfold SpherePacking.finiteDensity
  rw [vol_ball, ← ENNReal.ofReal_pow hR.le, ← ENNReal.ofReal_mul (by positivity)]

theorem ofReal_div_aux (a : ℝ) {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal (a * κ4) / ENNReal.ofReal (R ^ 4 * κ4) = ENNReal.ofReal (a / R ^ 4) := by
  have hk := κ4_pos
  rw [← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1; field_simp

/-- The attainment in Theorem 1.1, the statement `DensityAttained`: the lattice packing `√2D₄` has
density `π²/16`. -/
theorem D4_density : DensityAttained := by
  refine ⟨D4packing, rfl, rfl, ?_⟩
  have hk := κ4_pos
  -- integer radii `m ≤ R − 1` and `M ≥ R + 1`
  set m : ℝ → ℕ := fun R => ⌊R - 1⌋₊
  set M : ℝ → ℕ := fun R => ⌈R + 1⌉₊
  have hm_tend : Tendsto m atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_atTop_add_const_right _ (-1) tendsto_id)
  have hM_tend : Tendsto M atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)
  have hm_le : ∀ R, 1 ≤ R → (m R : ℝ) ≤ R - 1 := fun R hR => Nat.floor_le (by linarith)
  have hm_ge : ∀ R, (R - 2 : ℝ) < m R := fun R => by
    have := Nat.lt_floor_add_one (R - 1); simp only [m]; linarith
  have hM_ge : ∀ R, (R + 1 : ℝ) ≤ M R := fun R => Nat.le_ceil _
  have hM_le : ∀ R, 0 ≤ R → (M R : ℝ) < R + 2 := fun R hR => by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ R + 1); simp only [M]; linarith
  -- `(m/R)⁴ → 1` and `(M/R)⁴ → 1`
  have hratio_m : Tendsto (fun R : ℝ => ((m R : ℝ) / R) ^ 4) atTop (𝓝 1) := by
    have h1 : Tendsto (fun R : ℝ => (m R : ℝ) / R) atTop (𝓝 1) := by
      have lo : Tendsto (fun R : ℝ => 1 - 2 * R⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.const_mul 2)
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
      · filter_upwards [eventually_gt_atTop 0] with R hR
        rw [le_div_iff₀ hR]; have := hm_ge R; field_simp; linarith
      · filter_upwards [eventually_gt_atTop 1] with R hR
        rw [div_le_one (by linarith)]
        linarith [hm_le R hR.le]
    simpa using h1.pow 4
  have hratio_M : Tendsto (fun R : ℝ => ((M R : ℝ) / R) ^ 4) atTop (𝓝 1) := by
    have h1 : Tendsto (fun R : ℝ => (M R : ℝ) / R) atTop (𝓝 1) := by
      have hi : Tendsto (fun R : ℝ => 1 + 2 * R⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.const_mul 2)
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
      · filter_upwards [eventually_gt_atTop 0] with R hR
        rw [le_div_iff₀ hR]; linarith [hM_ge R]
      · filter_upwards [eventually_gt_atTop 0] with R hR
        rw [div_le_iff₀ hR]; have := hM_le R hR.le; field_simp; linarith
    simpa using h1.pow 4
  -- both bounds tend to `κ/8`
  have hlo : Tendsto (fun R : ℝ => (Nr (m R) : ℝ) / R ^ 4) atTop (𝓝 (κ4 / 8)) := by
    have := (tendsto_Nr.comp hm_tend).mul hratio_m
    rw [mul_one] at this
    apply this.congr'
    filter_upwards [eventually_gt_atTop 3] with R hR
    have hpos : (0 : ℝ) < m R := by linarith [hm_ge R]
    simp only [Function.comp]
    field_simp
  have hhi : Tendsto (fun R : ℝ => (Nr (M R) : ℝ) / R ^ 4) atTop (𝓝 (κ4 / 8)) := by
    have := (tendsto_Nr.comp hM_tend).mul hratio_M
    rw [mul_one] at this
    apply this.congr'
    filter_upwards [eventually_gt_atTop 0] with R hR
    have hpos : (0 : ℝ) < M R := by linarith [hM_ge R]
    simp only [Function.comp]
    field_simp
  have ht : Tendsto D4packing.finiteDensity atTop (𝓝 (ENNReal.ofReal (π ^ 2 / 16))) := by
    have e : π ^ 2 / 16 = κ4 / 8 := by rw [κ4_eq]; ring
    rw [e]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (ENNReal.tendsto_ofReal
        hlo) (ENNReal.tendsto_ofReal hhi)
    · filter_upwards [eventually_gt_atTop 1] with R hR
      rw [fd_eq_div (by linarith), ← ofReal_div_aux _ (by linarith)]
      gcongr
      calc ENNReal.ofReal ((Nr (m R) : ℝ) * κ4) ≤ ENNReal.ofReal ((Nr (R - 1) : ℝ) * κ4) := by
            apply ENNReal.ofReal_le_ofReal
            have := Nr_mono (hm_le R hR.le)
            gcongr
        _ ≤ _ := D4_balls_lower R
    · filter_upwards [eventually_gt_atTop 0] with R hR
      rw [fd_eq_div hR, ← ofReal_div_aux _ hR]
      gcongr
      calc volume (D4packing.balls ∩ ball 0
          R) ≤ ENNReal.ofReal ((Nr (R + 1) : ℝ) * κ4) := D4_balls_upper R
        _ ≤ _ := by
            apply ENNReal.ofReal_le_ofReal
            have := Nr_mono (hM_ge R)
            gcongr
  exact ht.limsup_eq

end D4Packing.PackingBounds
