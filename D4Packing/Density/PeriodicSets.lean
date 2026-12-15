/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Counts.Defs

/-!
# Periodic packing sets and the statement of (1.2)

A periodic packing set is a packing set `X` with `X + λ = X` for every `λ` in a lattice `Λ ⊂ ℝ⁴` of
rank `4`, together with a period: one site in each of its `m` orbits under `Λ` (Section 1). The
weighted count is `W_X(x) = Σ_{y∈X∖{x}} K₁(|x − y|)` (Section 1.2), and `EqVolume` is the statement
of the volume inequality (1.2).
-/

namespace D4Packing.PackingBounds

open Real

/-- A periodic packing set: a set `X` of centers at mutual distances at least `2`, invariant under a
lattice `Λ` of rank `4`, with a period `P`, a finite set of sites, one in each orbit of `Λ`. -/
structure PeriodicSet where
  /-- The set of centers. -/
  X : Set E4
  /-- `|x − y| ≥ 2` for distinct `x, y ∈ X`. -/
  sep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2 ≤ dist x y
  /-- The lattice `Λ`, a `ℤ`-submodule of `ℝ⁴`. -/
  Λ : Submodule ℤ E4
  /-- `Λ` is discrete. -/
  disc : DiscreteTopology Λ
  /-- `Λ` spans `ℝ⁴`, so that it has rank `4`. -/
  zlat : IsZLattice ℝ Λ
  /-- `X + λ ⊆ X` for every `λ ∈ Λ`. -/
  inv : ∀ x ∈ X, ∀ v ∈ Λ, x + v ∈ X
  /-- The period. -/
  P : Finset E4
  /-- The period consists of sites. -/
  P_sub : ∀ p ∈ P, p ∈ X
  /-- Every site is congruent modulo `Λ` to exactly one site of the period. -/
  P_rep : ∀ x ∈ X, ∃! p, p ∈ P ∧ x - p ∈ Λ

/-- The weighted count `W_X(x) = Σ_{y∈X∖{x}} K₁(|x − y|)`. -/
noncomputable def Wcount (X : Set E4) (x : E4) : ℝ :=
  ∑' y : (X \ {x} : Set E4), K1 (dist x y)

/-- The volume `V` of a fundamental domain of the lattice, its covolume. -/
noncomputable def PeriodicSet.V (D : PeriodicSet) : ℝ :=
  haveI := D.disc; haveI := D.zlat; ZLattice.covolume D.Λ

/-- **(1.2).** A periodic packing `X` with `m` centers in a fundamental domain of volume `V`
satisfies `V ≥ (1179/100) m − (379/2400) Σ_x W_X(x)`, the sum running over the `m` centers in the
fundamental domain. (The `m` centers are the period `P`.) -/
def EqVolume : Prop :=
  ∀ D : PeriodicSet, (1179 / 100 : ℝ) * D.P.card - 379 / 2400 * ∑ p ∈ D.P, Wcount D.X p ≤ D.V

end D4Packing.PackingBounds
