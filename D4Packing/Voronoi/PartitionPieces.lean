/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Voronoi.NullFlags

/-!
# Proposition 2.9, the partition of `Z_p`

Clauses 1 to 5 of `StatedOnly.PropPartition`, the partition part of Proposition 2.9, for a site of a
periodic packing set, from Lemma 2.2 (`LemSites`); and the step that two flags of one order with
different apex directions meet in a null set, because a point inside both determines the apex
direction by the walk of the proof of Proposition 2.9.
-/

namespace D4Packing.Voronoi

open MeasureTheory Metric Set Real D4Packing.CellBounds D4Packing.PackingBounds

/-- Part of **Proposition 2.9** (clauses 1 to 5 of `StatedOnly.PropPartition`), from Lemma 2.2. For
a site `p` of a periodic packing set: the flags of every order that begins at `p` lie in `Z_p`,
with a measurable set of apex directions that depends only on the set of sites; `U_p ⊆ Z_p`; `U_p`
and the flags cover `Z_p` up to a null set; `U_p` meets the flags of each order in a null set; the
flags of two different orders meet in a null set. -/
theorem prop_partition_clauses_1_to_5 (hsites : LemSites) (D : PeriodicSet) (p : E4)
    (hp : p ∈ D.X) :
    (∀ a : OrdAll D.X p, piece D.X a.2.1 ⊆ Zcell D.X p ∧ MeasurableSet (apexDirs D.X a.2.1) ∧
      ∀ σ : Equiv.Perm (Fin (a.1 + 1)), apexDirs D.X (a.2.1 ∘ σ) = apexDirs D.X a.2.1) ∧
    Uset D.X p ⊆ Zcell D.X p ∧
    volume (Zcell D.X p \ (Uset D.X p ∪ ⋃ a : OrdAll D.X p, piece D.X a.2.1)) = 0 ∧
    (∀ a : OrdAll D.X p, volume (Uset D.X p ∩ piece D.X a.2.1) = 0) ∧
    (∀ a b : OrdAll D.X p, a ≠ b → volume (piece D.X a.2.1 ∩ piece D.X b.2.1) = 0) := by
  obtain ⟨h1, h2⟩ := prop_partition_containments hsites D.X D.sep p
  exact ⟨h1, h2, volume_Zcell_diff_cover hsites D.sep hp, fun a => volume_Uset_inter_piece hsites a,
    fun a b hab => volume_piece_inter_piece hsites a b hab⟩

variable {X : Set E4} {k : ℕ} {x : Fin (k + 1) → E4}

end D4Packing.Voronoi
