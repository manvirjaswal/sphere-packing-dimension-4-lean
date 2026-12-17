/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import D4Packing.Density.CountBound
import D4Packing.Basic.DensityStatement

/-!
# The volume of a ball in `ℝ⁴`

A ball of radius `r` in `ℝ⁴` has volume `π²/2 · r⁴` (`vol_ball`, `vol_closedBall`, `κ4_eq`). Also,
the centers of a sphere packing of separation `2` are at mutual distances at least `2`
(`packing_sep`). The bound of Theorem 1.1 is proved in `D4Packing/Density/Union.lean`.
-/

namespace D4Packing.PackingBounds

open Finset MeasureTheory Metric ENNReal Real Filter Topology

/-- The volume of the unit ball of `ℝ⁴`, `κ = π^{4/2}/Γ(4/2 + 1) = π²/2`. -/
noncomputable def κ4 : ℝ := √π ^ 4 / Real.Gamma (4 / 2 + 1)

theorem κ4_eq : κ4 = π ^ 2 / 2 := by
  unfold κ4
  have h3 : (4 : ℝ) / 2 + 1 = (2 : ℕ) + 1 := by norm_num
  rw [h3, Real.Gamma_nat_eq_factorial]
  have : √π ^ 4 = π ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt Real.pi_pos.le]
  rw [this]; norm_num

theorem κ4_pos : 0 < κ4 := by rw [κ4_eq]; positivity

theorem vol_ball (x : E4) (r :
    ℝ) : volume (ball x r) = ENNReal.ofReal r ^ 4 * ENNReal.ofReal κ4 := by
  rw [EuclideanSpace.volume_ball]; simp [κ4]

theorem vol_closedBall (x : E4) (r : ℝ) :
    volume (closedBall x r) = ENNReal.ofReal r ^ 4 * ENNReal.ofReal κ4 := by
  rw [EuclideanSpace.volume_closedBall]; simp [κ4]

theorem packing_sep (S : SpherePacking 4) (h2 : S.separation = 2) :
    ∀ x ∈ S.centers, ∀ y ∈ S.centers, x ≠ y → 2 ≤ dist x y := by
  intro x hx y hy hxy
  have := @S.centers_dist ⟨x, hx⟩ ⟨y, hy⟩ (fun e => hxy (Subtype.mk.inj e))
  rw [h2] at this; exact this

end D4Packing.PackingBounds
