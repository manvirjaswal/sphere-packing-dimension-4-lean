/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Voronoi.SumGlobal
import D4Packing.Cells.Flags.Theorem

/-!
# The volume inequality (1.2) from Lemmas 2.2 and 2.7 and the inequalities (2.4)–(2.7)

Theorem 2.4 follows from Lemma 2.2 (`LemSites`), Lemma 2.7 (`LemLaw`) and the inequalities
(2.4)–(2.7) for the `F` of (2.1) (`Ineqs24to27`), by `thm_flags`; with the summation of Section 2.5
(`summation`) this gives (1.2) for periodic packing sets (`EqVolume`) from the same three
statements.
-/

namespace D4Packing.Voronoi

open D4Packing.CellBounds D4Packing.PackingBounds

/-- **(1.2)** for periodic packing sets, from Lemma 2.2, Lemma 2.7 and (2.4)–(2.7): the statement
`EqVolume` holds. -/
theorem volume_of_hyps (hsites : LemSites) (hlaw : LemLaw) (hineq : Ineqs24to27) : EqVolume :=
  summation hsites (thm_flags hsites hlaw hineq)

end D4Packing.Voronoi
