/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Voronoi.Theta
import D4Packing.Voronoi.Statements

/-!
# Proposition 2.9

Proposition 2.9, all seven clauses of `StatedOnly.PropPartition`, from Lemma 2.2 (`LemSites`):
clauses 1 to 5 are `prop_partition_clauses_1_to_5`, clause 6 is `prop_partition_clause_6` and
clause 7 is `prop_partition_clause_7`. The last sentence of the proposition, that the Voronoi cells
of a period tile a fundamental domain of the period lattice and their volumes add up to `V`, needs
no hypothesis: `periodicSet_isAddFundamentalDomain_voronoi` and
`periodicSet_sum_volume_voronoiCell`.
-/

namespace D4Packing.Voronoi

open MeasureTheory D4Packing.CellBounds D4Packing.PackingBounds

/-- **Proposition 2.9**, from Lemma 2.2: the statement `StatedOnly.PropPartition` holds. -/
theorem prop_partition (hsites : LemSites) : StatedOnly.PropPartition := by
  intro D p hp
  obtain ⟨h1, h2, h3, h4, h5⟩ := prop_partition_clauses_1_to_5 hsites D p hp
  exact ⟨h1, h2, h3, h4, h5, prop_partition_clause_6 hsites D p hp,
      prop_partition_clause_7 hsites D p hp⟩

end D4Packing.Voronoi
