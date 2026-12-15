/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Volume.Sites
import D4Packing.Voronoi.SumFinal
import D4Packing.Flags.DeletionLaw.Main

/-!
# Theorem 2.4 and (1.2) from the inequalities (2.4)–(2.7)

With Lemma 2.2 (`lem_sites`) and Lemma 2.7 (`lem_law`) proved, Theorem 2.4 (`ThmFlags`) and
the volume inequality (1.2) for periodic packing sets (`EqVolume`) rest only on the
inequalities (2.4)–(2.7) for the `F` of (2.1), the statement `Ineqs24to27`.
-/

namespace D4Packing.VolumeBound

open D4Packing.CellBounds D4Packing.PackingBounds

/-- Theorem 2.4 from the statement of (2.4)–(2.7). -/
theorem thmFlags_of_ineqs24to27 (hineq : Ineqs24to27) : ThmFlags :=
  D4Packing.CellBounds.thm_flags lem_sites D4Packing.CellBounds.DeletionLaw.lem_law hineq

/-- (1.2) for periodic packing sets from the statement of (2.4)–(2.7). -/
theorem eqVolume_of_ineqs24to27 (hineq : Ineqs24to27) : EqVolume :=
  D4Packing.Voronoi.volume_of_hyps lem_sites D4Packing.CellBounds.DeletionLaw.lem_law hineq

end D4Packing.VolumeBound
