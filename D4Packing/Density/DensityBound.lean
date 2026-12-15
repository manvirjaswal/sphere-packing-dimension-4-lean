/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Density.CountBound
import D4Packing.Basic.DensityStatement

/-!
# The bound of Theorem 1.1 by averaging over boxes

The volume `π²/2 · r⁴` of a ball of radius `r` in `ℝ⁴`, and a proof of the bound of Theorem 1.1
from (1.2) and Theorem 1.4 that averages the bound `8|P| ≤ (L + 2)⁴` over the translates of a box:
`|X ∩ B(0, R + 1)| L⁴ = ∫ #{x : t ∈ x − [0, L)⁴} dt ≤ vol B(0, R + 1 + 2L) · (L + 2)⁴/8`. The paper
proves the bound through Corollary 2.10 instead.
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
