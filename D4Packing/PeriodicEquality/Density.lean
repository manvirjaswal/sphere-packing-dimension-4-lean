/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.PeriodicEquality.LatticeCount
import D4Packing.PeriodicEquality.Representatives
import D4Packing.Lattice.Density

/-!
# The density of a periodic packing

The density formula of Section 1: a periodic packing with `m` centers in a fundamental domain of
volume `V` has density `(π²/2) m/V`, for every lattice of periods and every period. The unit balls
about `p + λ`, for `p` in the period and `λ ∈ Λ` with `|λ| ≤ R ∓ (b + 1)`, lie in `B(0, R)` and
cover the balls inside it, and the lattice points of norm at most `r` number
`vol B(0, 1) r⁴/V + o(r⁴)`. When the density is `π²/16`, `V = 8m`.
-/

namespace D4Packing.PeriodicEquality
open D4Packing.PackingBounds Finset MeasureTheory Metric Filter Topology Real

theorem period_volume_pos (D : PeriodicSet) : 0 < D.V := by
  have := D.disc
  have := D.zlat
  exact ZLattice.covolume_pos D.Λ volume

theorem period_pair_injective (D : PeriodicSet) {p q v w : E4}
    (hp : p ∈ D.P) (hq : q ∈ D.P) (hv : v ∈ D.Λ) (hw : w ∈ D.Λ)
    (he : p + v = q + w) : (p, v) = (q, w) := by
  have h := D.P_rep (p + v) (D.inv p (D.P_sub p hp) v hv)
  have hpq : p = q := h.unique ⟨hp, by simpa using hv⟩
    ⟨hq, by rw [he, add_sub_cancel_left]; exact hw⟩
  subst q
  exact Prod.ext rfl (add_left_cancel he)

section
variable (D : PeriodicSet)
attribute [local instance] PeriodicSet.disc PeriodicSet.zlat

/-- The union of the unit balls about `p + λ`, for `p` in the period and `λ ∈ Λ` with `|λ| ≤ r`. -/
def translatedBalls (r : ℝ) : Set E4 :=
  ⋃ u ∈ D.P ×ˢ latticeSlice D.Λ r, ball (u.1 + u.2) 1

theorem translatedBalls_volume (r : ℝ) :
    volume (translatedBalls D r) =
      ENNReal.ofReal ((D.P.card : ℝ) * (latticeSlice D.Λ r).card * κ4) := by
  have hd : Set.PairwiseDisjoint (↑(D.P ×ˢ latticeSlice D.Λ r) : Set (E4 × E4))
      (fun u => ball (u.1 + u.2) 1) := by
    rintro ⟨p, v⟩ hpv ⟨q, w⟩ hqw hn
    obtain ⟨hp, hv⟩ := mem_product.mp hpv
    obtain ⟨hq, hw⟩ := mem_product.mp hqw
    have hv' := ((mem_latticeSlice D.Λ).mp hv).2
    have hw' := ((mem_latticeSlice D.Λ).mp hw).2
    have h := D.sep _ (D.inv p (D.P_sub p hp) v hv') _ (D.inv q (D.P_sub q hq) w hw')
      (fun he => hn (period_pair_injective D hp hq hv' hw' he))
    apply ball_disjoint_ball
    norm_num
    exact h
  unfold translatedBalls
  rw [measure_biUnion_finset hd (fun _ _ => measurableSet_ball)]
  simp_rw [vol_ball]
  rw [sum_const, nsmul_eq_mul, card_product, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, Nat.cast_mul]

/-- With `|p| ≤ b` on the period, the radius `R − (b + 1)` takes in only balls inside `B(0, R)`,
and the radius `R + (b + 1)` all balls meeting it. -/
theorem translatedBalls_bounds (S : SpherePacking 4) (h₂ : S.separation = 2)
    (hX : D.X = S.centers) {b : ℝ} (hb : ∀ p ∈ D.P, ‖p‖ ≤ b) (R : ℝ) :
    translatedBalls D (R + -(b + 1)) ⊆ S.balls ∩ ball 0 R ∧
    S.balls ∩ ball 0 R ⊆ translatedBalls D (R + (b + 1)) := by
  have radius : S.separation / 2 = 1 := by rw [h₂]; norm_num
  constructor
  · intro z hz
    simp only [translatedBalls, Set.mem_iUnion, mem_product, mem_latticeSlice] at hz
    obtain ⟨⟨p, v⟩, ⟨hp, hv, hvL⟩, hzv⟩ := hz
    change z ∈ ball (p + v) 1 at hzv
    refine ⟨?_, ?_⟩
    · have hx : p + v ∈ S.centers := hX ▸ D.inv p (D.P_sub p hp) v hvL
      simp only [SpherePacking.balls, Set.mem_iUnion, radius]
      exact ⟨⟨p + v, hx⟩, hzv⟩
    · rw [mem_ball] at hzv ⊢
      have h := dist_triangle z (p + v) 0
      simp only [dist_zero_right] at h ⊢
      change ‖v‖ ≤ R + -(b + 1) at hv
      linarith [norm_add_le p v, hb p hp]
  · rintro z ⟨hz, hzR⟩
    simp only [SpherePacking.balls, Set.mem_iUnion, radius] at hz
    obtain ⟨⟨x, hx⟩, hzx⟩ := hz
    obtain ⟨p, ⟨hp, hv⟩, _⟩ := D.P_rep x (by rw [hX]; exact hx)
    simp only [translatedBalls, Set.mem_iUnion, mem_product, mem_latticeSlice]
    refine ⟨(p, x - p), ⟨hp, ?_, hv⟩, ?_⟩
    · change ‖x - p‖ ≤ R + (b + 1)
      change z ∈ ball x 1 at hzx
      rw [mem_ball, dist_comm] at hzx
      rw [mem_ball] at hzR
      have h := dist_triangle x z 0
      rw [dist_zero_right] at h
      linarith [norm_sub_le x p, hb p hp]
    · change z ∈ ball (p + (x - p)) 1
      rw [show p + (x - p) = x by abel]
      exact hzx

/-- The density formula of Section 1: the fraction of `B(0, R)` covered by the balls tends to
`m κ/V`, where `κ = π²/2`; here `m` may be `0`. -/
theorem periodic_density_limit (S : SpherePacking 4) (h₂ : S.separation = 2)
    (hX : D.X = S.centers) :
    Tendsto S.finiteDensity atTop
      (𝓝 (ENNReal.ofReal ((D.P.card : ℝ) * κ4 / D.V))) := by
  obtain ⟨b, hb⟩ := isBounded_iff_forall_norm_le.mp D.P.finite_toSet.isBounded
  have unit : volume.real (closedBall (0 : E4) 1) = κ4 := by
    rw [measureReal_def, vol_closedBall]
    simp [κ4_pos.le]
  have limit (a : ℝ) :
      Tendsto (fun R : ℝ => ENNReal.ofReal
        ((D.P.card : ℝ) * (latticeSlice D.Λ (R + a)).card / R ^ 4)) atTop
        (𝓝 (ENNReal.ofReal ((D.P.card : ℝ) * κ4 / D.V))) := by
    have h := shifted_latticeSlice_limit D.Λ D.P.card a
    rw [unit] at h
    exact ENNReal.tendsto_ofReal h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (limit (-(b + 1))) (limit (b + 1))
  · filter_upwards [eventually_gt_atTop 0] with R hR
    rw [SpherePacking.finiteDensity, vol_ball, ← ENNReal.ofReal_pow hR.le,
      ← ENNReal.ofReal_mul (by positivity), ← ofReal_div_aux _ hR,
      ← translatedBalls_volume]
    gcongr
    exact (translatedBalls_bounds D S h₂ hX hb R).1
  · filter_upwards [eventually_gt_atTop 0] with R hR
    rw [SpherePacking.finiteDensity, vol_ball, ← ENNReal.ofReal_pow hR.le,
      ← ENNReal.ofReal_mul (by positivity), ← ofReal_div_aux _ hR,
      ← translatedBalls_volume]
    gcongr
    exact (translatedBalls_bounds D S h₂ hX hb R).2

/-- A periodic packing of density `π²/16` has `V = 8m`, as in the proof of Theorem 1.2. -/
theorem period_volume_eq (S : SpherePacking 4) (h₂ : S.separation = 2)
    (hX : D.X = S.centers) (hd : S.density = ENNReal.ofReal (π ^ 2 / 16)) :
    D.V = 8 * (D.P.card : ℝ) := by
  have hv := period_volume_pos D
  have hk := κ4_pos
  have h : ENNReal.ofReal ((D.P.card : ℝ) * κ4 / D.V) = ENNReal.ofReal (κ4 / 8) := by
    rw [← (periodic_density_limit D S h₂ hX).limsup_eq]
    rw [show κ4 / 8 = π ^ 2 / 16 by rw [κ4_eq]; ring]
    exact hd
  have e := (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp h
  apply mul_left_cancel₀ hk.ne'
  linarith [(div_eq_div_iff hv.ne' (by norm_num : (8 : ℝ) ≠ 0)).mp e]

end
end D4Packing.PeriodicEquality
