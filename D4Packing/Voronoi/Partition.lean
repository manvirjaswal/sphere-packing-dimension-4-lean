/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Voronoi.Cells
import D4Packing.Density.PeriodicSets
import D4Packing.Basic.Defs

/-!
# The Voronoi cells of a period: the last sentence of Proposition 2.9

The Voronoi cells of the sites of a period meet pairwise in null sets, their union is a fundamental
domain of the period lattice up to null sets, and their volumes add up to the covolume `V`: the
last sentence of Proposition 2.9, with no hypothesis. These are the general statements
`isAddFundamentalDomain_voronoi` and `sum_measure_voronoiCell_eq_covolume` applied to the periodic
packing sets of (1.2) (`PeriodicSet`, in `ℝ⁴`) and to a `PeriodicSpherePacking d` in every
dimension.
The hypothesis `D.P.Nonempty`, that there is at least one site, is needed: for the empty set of
sites there are no Voronoi cells, while the covolume is positive.
-/

namespace D4Packing.Voronoi

open MeasureTheory D4Packing.PackingBounds

/-- Part of **Proposition 2.9**: the union of the Voronoi cells of the sites of a period is a
fundamental domain of the period lattice `Λ` up to null sets. (The period is `D.P`, assumed
nonempty.) -/
theorem periodicSet_isAddFundamentalDomain_voronoi (D : PeriodicSet) (hne : D.P.Nonempty) :
    IsAddFundamentalDomain D.Λ (⋃ p ∈ D.P, voronoiCell D.X p) volume :=
  D4Packing.Voronoi.isAddFundamentalDomain_voronoi volume (by norm_num : (0 :
      ℝ) < 2) D.sep D.inv D.P_sub D.P_rep hne

/-- Part of **Proposition 2.9**: the volumes of the Voronoi cells of the sites of a period add up
to `V`. (The period is `D.P`, assumed nonempty.) -/
theorem periodicSet_sum_volume_voronoiCell (D : PeriodicSet) (hne : D.P.Nonempty) :
    ∑ p ∈ D.P, volume (voronoiCell D.X p) = ENNReal.ofReal D.V := by
  have := D.disc
  have := D.zlat
  exact D4Packing.Voronoi.sum_measure_voronoiCell_eq_covolume volume (by norm_num : (0 :
      ℝ) < 2) D.sep D.inv
    D.P_sub D.P_rep hne

/-- The Voronoi cell of a site of the period has finite volume. -/
theorem periodicSet_volume_voronoiCell_ne_top (D : PeriodicSet) (hne : D.P.Nonempty) {p : E4}
    (hp : p ∈ D.P) : volume (voronoiCell D.X p) ≠ ⊤ := by
  intro htop
  have h := periodicSet_sum_volume_voronoiCell D hne
  have hle : volume (voronoiCell D.X p) ≤ ∑ q ∈ D.P, volume (voronoiCell D.X q) :=
    Finset.single_le_sum (f := fun q => volume (voronoiCell D.X q)) (fun _ _ => zero_le) hp
  rw [h, htop] at hle
  exact ENNReal.ofReal_ne_top (top_le_iff.1 hle)

/-- `periodicSet_sum_volume_voronoiCell` with real volumes. -/
theorem periodicSet_sum_volume_real_voronoiCell (D : PeriodicSet) (hne : D.P.Nonempty) :
    ∑ p ∈ D.P, volume.real (voronoiCell D.X p) = D.V := by
  have h := periodicSet_sum_volume_voronoiCell D hne
  have hV : 0 ≤ D.V := by
    have := D.disc
    have := D.zlat
    exact (ZLattice.covolume_pos D.Λ volume).le
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_sum fun p hp => periodicSet_volume_voronoiCell_ne_top D hne hp,
      ENNReal.toReal_ofReal hV] at h2
  exact h2

end D4Packing.Voronoi
