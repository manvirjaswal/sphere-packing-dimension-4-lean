/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs

/-!
# Lattice points in balls

A lattice `Λ ⊂ ℝ⁴` of rank `4` has `vol B(0, 1) r⁴/vol(ℝ⁴/Λ) + o(r⁴)` points of norm at most `r`,
also when `r` is shifted by a constant; this gives the density formula of Section 1.
-/

namespace D4Packing.PeriodicEquality
open MeasureTheory Metric Filter Topology Module
local notation "Space" => EuclideanSpace ℝ (Fin 4)

variable (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L]

omit [IsZLattice ℝ L] in
theorem latticeSlice_finite (r : ℝ) :
    (closedBall (0 : Space) r ∩ (L : Set Space)).Finite := by
  refine finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete isBounded_closedBall ?_
  let _ : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
  exact AddSubgroup.isClosed_of_discreteTopology (U := L.toAddSubgroup)

/-- The finite set of lattice points of norm at most `r`. -/
noncomputable def latticeSlice (r : ℝ) : Finset Space :=
  (latticeSlice_finite L r).toFinset

omit [IsZLattice ℝ L] in
theorem mem_latticeSlice {x : Space} {r : ℝ} :
    x ∈ latticeSlice L r ↔ ‖x‖ ≤ r ∧ x ∈ L := by
  simp [latticeSlice, mem_closedBall]

/-- The count of lattice points in balls, from the count for sublevel sets of the homogeneous
function `x ↦ |x|⁴`. -/
theorem latticeSlice_limit :
    Tendsto (fun r : ℝ => ((latticeSlice L r).card : ℝ) / r ^ 4)
      atTop (𝓝 (volume.real (closedBall (0 : Space) 1) / ZLattice.covolume L)) := by
  have level (r : ℝ) (hr : 0 ≤ r) :
      {x : Space | x ∈ Set.univ ∧ ‖x‖ ^ 4 ≤ r ^ 4} = closedBall 0 r := by
    ext x
    simp [mem_closedBall, pow_le_pow_iff_left₀ (norm_nonneg x) hr (by decide : 4 ≠ 0)]
  have unit := level 1 zero_le_one
  rw [one_pow] at unit
  have h := ZLattice.covolume.tendsto_card_le_div' L
    (X := Set.univ) (F := fun x => ‖x‖ ^ 4)
    (fun _ _ _ _ => Set.mem_univ _)
    (by
      intro x r hr
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, mul_pow, finrank_euclideanSpace_fin])
    (by rw [unit]; exact isBounded_closedBall)
    (by rw [unit]; exact measurableSet_closedBall)
    (by rw [unit, frontier_closedBall _ one_ne_zero]; exact Measure.addHaar_sphere _ _ _)
  rw [unit] at h
  apply (h.comp (tendsto_pow_atTop (by decide : 4 ≠ 0))).congr'
  filter_upwards [eventually_ge_atTop 0] with r hr
  simp only [Function.comp_apply, level r hr,
    Nat.card_eq_card_finite_toFinset (latticeSlice_finite L r), latticeSlice]

/-- The same count times `m`, at the radius `R + a` for a constant `a` but divided by `R⁴`. -/
theorem shifted_latticeSlice_limit (m : ℕ) (a : ℝ) :
    Tendsto (fun R : ℝ => (m : ℝ) * (latticeSlice L (R + a)).card / R ^ 4)
      atTop (𝓝 ((m : ℝ) * volume.real (closedBall (0 : Space) 1) / ZLattice.covolume L)) := by
  have shift : Tendsto (fun R : ℝ => R + a) atTop atTop :=
    tendsto_atTop_add_const_right _ a tendsto_id
  have ratio : Tendsto (fun R : ℝ => (1 + a * R⁻¹) ^ 4) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_inv_atTop_zero.const_mul a)).pow 4
  have h := (((latticeSlice_limit L).comp shift).const_mul (m : ℝ)).mul ratio
  rw [mul_one, ← mul_div_assoc] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0, shift.eventually (eventually_gt_atTop 0)]
    with R hR hRa
  simp only [Function.comp_apply]
  field_simp

end D4Packing.PeriodicEquality
