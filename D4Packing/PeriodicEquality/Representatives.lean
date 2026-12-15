/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Density.DensityBound

/-!
# A period of a periodic packing

For a periodic packing with lattice of periods `Λ`, the centers in a half-open fundamental
parallelepiped of `Λ` form a period: one center in each orbit of `Λ`.
-/

namespace D4Packing.PeriodicEquality
open D4Packing.PackingBounds MeasureTheory Metric Module

/-- A periodic packing gives a periodic packing set with the same centers and lattice, whose period
is the set of centers in a half-open fundamental domain `F`, and `V` is the volume of `F`. -/
theorem periodic_representatives (S : PeriodicSpherePacking 4) (h₂ : S.separation = 2) :
    ∃ D : PeriodicSet, D.X = S.centers ∧ D.Λ = S.lattice ∧
      ∃ F : Set E4, IsAddFundamentalDomain S.lattice F volume ∧
        D.V = volume.real F ∧ (D.P : Set E4) = S.centers ∩ F := by
  classical
  have := S.lattice_discrete
  have := S.lattice_isZLattice
  have := ZLattice.module_finite ℝ S.lattice
  have := ZLattice.module_free ℝ S.lattice
  let b := Free.chooseBasis ℤ S.lattice
  let e := b.ofZLatticeBasis ℝ S.lattice
  have he : Submodule.span ℤ (Set.range e) = S.lattice :=
    b.ofZLatticeBasis_span ℝ S.lattice
  let F := ZSpan.fundamentalDomain e
  have hF : IsAddFundamentalDomain S.lattice F volume :=
    ZLattice.isAddFundamentalDomain b volume
  have sep := packing_sep S.toSpherePacking h₂
  have fin : (S.centers ∩ F).Finite := by
    obtain ⟨r, hr⟩ := (isBounded_iff_subset_closedBall (0 : E4)).mp
      (ZSpan.fundamentalDomain_isBounded e)
    exact (sep_inter_ball_finite sep r).subset (Set.inter_subset_inter_right _ hr)
  have inv : ∀ x ∈ S.centers, ∀ v ∈ S.lattice, x + v ∈ S.centers := by
    intro x hx v hv
    rw [add_comm]
    exact S.lattice_action hv hx
  have rep : ∀ x ∈ S.centers, ∃! p, p ∈ fin.toFinset ∧ x - p ∈ S.lattice := by
    intro x hx
    have hf : (ZSpan.floor e x : E4) ∈ S.lattice := he.le (ZSpan.floor e x).property
    refine ⟨ZSpan.fract e x, ⟨(Set.Finite.mem_toFinset _).mpr
      ⟨?_, ZSpan.fract_mem_fundamentalDomain e x⟩, ?_⟩, ?_⟩
    · rw [ZSpan.fract_apply, sub_eq_add_neg]
      exact inv x hx _ (S.lattice.neg_mem hf)
    · rw [ZSpan.fract_apply, sub_sub_cancel]
      exact hf
    · rintro p ⟨hp, hxp⟩
      have hpF : p ∈ F := ((Set.Finite.mem_toFinset _).mp hp).2
      calc p = ZSpan.fract e p := (ZSpan.fract_eq_self.mpr hpF).symm
        _ = ZSpan.fract e x := (ZSpan.fract_eq_fract e p x).mpr (by
          rw [he, add_comm, ← sub_eq_add_neg]
          exact hxp)
  let D : PeriodicSet :=
    { X := S.centers
      sep := sep
      Λ := S.lattice
      disc := S.lattice_discrete
      zlat := S.lattice_isZLattice
      inv := inv
      P := fin.toFinset
      P_sub := fun _ hp => ((Set.Finite.mem_toFinset _).mp hp).1
      P_rep := rep }
  exact ⟨D, rfl, rfl, F, hF,
    ZLattice.covolume_eq_measure_fundamentalDomain S.lattice volume hF, fin.coe_toFinset⟩

end D4Packing.PeriodicEquality
