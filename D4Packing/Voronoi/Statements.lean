/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Voronoi.FlagDefs

/-!
# Lemma 2.3, Proposition 2.9 and the summation behind (1.2), as statements

The statements of Section 2 about flags and Voronoi cells, each written out as a `Prop`: Lemma 2.3
(`LemFlag`), Proposition 2.9 (`PropPartition`), the bounded Voronoi cells of Section 2.5, the volume
of `U_p`, the two ways of listing the orders of a set of sites, and the summation in the proof of
(1.2) (`Summation`). Lemma 2.3 is proved in `lem_flag`, Proposition 2.9 in `prop_partition`, the
summation in `summation_stated`, each from Lemma 2.2 where it is needed.
-/

namespace D4Packing.Voronoi.StatedOnly

open MeasureTheory Metric Set Real D4Packing.CellBounds D4Packing.Voronoi D4Packing.PackingBounds

/-- **Lemma 2.3.** Let `Ξ` be the volume of a flag, `Ω` the fraction of the unit `3`-sphere of
directions at `x₀` along which rays from `x₀` enter the flag, and `Θ` the fraction of the unit
`2`-sphere of directions at `q₁` orthogonal to `x₁ − x₀` along which rays from `q₁` enter the face
of the flag opposite `x₀`. For `k ≤ 3` these are densities with respect to the apex direction `e`,
taken with counting measure for `k = 3`, length on the unit circle for `k = 2` and area on the unit
`2`-sphere for `k = 1`. Then `Ξ = D h/24`, `Ω = D h/(4π²) 𝔼 ∫₀¹ λ² dλ/(h² + λ²t²)²` and
`Θ = D/(8π) 𝔼 t⁻³`. (Here the order is `x : Fin (k + 1) → ℝ⁴` with `SmallSet X x`, the flag and its
face opposite `x₀` are `flag x a` and `flagFace x a`, and the right sides are `Vform`, `Ωform` and
`Θform`; for `k ≤ 3` a density means that for every measurable set `Γ` of apex directions the union
of the flags with apex direction in `Γ` has volume and fractions equal to the right side times
`apexMeas x Γ`.) -/
def LemFlag : Prop :=
  ∀ (X : Set E4) (k : ℕ) (x : Fin (k + 1) → E4), SmallSet X x →
    (k = 4 →
      volume.real (flag x 0) = Vform k (sI x 1) (sI x 2) (sI x 3) (sI x 4) ∧
      dirFrac (x 0) (flag x 0) = Ωform k (sI x 1) (sI x 2) (sI x 3) (sI x 4) ∧
      dirFracPerp (x 1 - x 0) (qI x 0 1) (flagFace x 0) =
        Θform k (sI x 1) (sI x 2) (sI x 3) (sI x 4)) ∧
    (k ≤ 3 → ∀ Γ : Set E4, MeasurableSet Γ → (∀ e ∈ Γ, IsApexDir x e) →
      volume.real (⋃ e ∈ Γ, flag x (apex x e)) =
        Vform k (sI x 1) (sI x 2) (sI x 3) (sI x 4) * apexMeas x Γ ∧
      dirFrac (x 0) (⋃ e ∈ Γ, flag x (apex x e)) =
        Ωform k (sI x 1) (sI x 2) (sI x 3) (sI x 4) * apexMeas x Γ ∧
      dirFracPerp (x 1 - x 0) (qI x 0 1) (⋃ e ∈ Γ, flagFace x (apex x e)) =
        Θform k (sI x 1) (sI x 2) (sI x 3) (sI x 4) * apexMeas x Γ)

/-- **Proposition 2.9.** Up to null sets, `Z_p` is the disjoint union of a set `U_p` swept by
segments of length `√2` from `p` in a set of directions, and of flags that begin at `p`. Each flag
belongs to a set `S ∋ p` of `k + 1` sites with circumradius less than `√2`, `1 ≤ k ≤ 4`, and for
`k ≤ 3` to an apex of `S`, the apex directions forming a measurable set `𝒜_S` that depends only on
`S`. For each set `S` that carries one of these flags, the flags of all `(k + 1)!` orders of `S`
occur, each in the Voronoi cell of its first site, with the same apex directions. The fractions `Ω`
of the flags that begin at `p`, together with the fraction of directions swept by `U_p`, sum to `1`.
For every ordered pair `(p, p')` of distinct sites with `|p − p'| < 2√2`, the fractions `Θ` of the
flags whose first edge is `p p'` sum to `1`. (Here the sites are those of a periodic packing set
`D.X`, the flags of an order `a` that begins at `p` are `piece D.X a.2.1`, and `U_p`, `Z_p`, `𝒜_S`
are `Uset`, `Zcell`, `apexDirs`. The seven clauses below, as other files number them: 1, the flags
of an order lie in `Z_p` and its apex directions form a measurable set that does not change when
the order is permuted; 2, `U_p ⊆ Z_p`; 3, `U_p` and the flags cover `Z_p` up to a null set; 4 and 5,
`U_p` and the flags of different orders meet pairwise in null sets; 6 and 7, the sums of `Ω` and of
`Θ`. The last sentence of the proposition, on the Voronoi cells of a period, is
`periodicSet_isAddFundamentalDomain_voronoi` and `periodicSet_sum_volume_voronoiCell`.) -/
def PropPartition : Prop :=
  ∀ D : PeriodicSet, ∀ p ∈ D.X,
    (∀ a : OrdAll D.X p, piece D.X a.2.1 ⊆ Zcell D.X p ∧ MeasurableSet (apexDirs D.X a.2.1) ∧
      ∀ σ : Equiv.Perm (Fin (a.1 + 1)), apexDirs D.X (a.2.1 ∘ σ) = apexDirs D.X a.2.1) ∧
    Uset D.X p ⊆ Zcell D.X p ∧
    volume (Zcell D.X p \ (Uset D.X p ∪ ⋃ a : OrdAll D.X p, piece D.X a.2.1)) = 0 ∧
    (∀ a : OrdAll D.X p, volume (Uset D.X p ∩ piece D.X a.2.1) = 0) ∧
    (∀ a b : OrdAll D.X p, a ≠ b → volume (piece D.X a.2.1 ∩ piece D.X b.2.1) = 0) ∧
    dirFrac p (Uset D.X p) + ∑' a : OrdAll D.X p, dirFrac p (piece D.X a.2.1) = 1 ∧
    ∀ p' ∈ D.X, p' ≠ p → dist p p' < 2 * √2 →
      ∑' a : {a : OrdAll D.X p // a.2.1 1 = p'},
        dirFracPerp (p' - p) (midpoint ℝ p p') (pieceFace D.X a.1.2.1) = 1

/-- The volume of `U_p` is `2π²`, the volume of the ball of radius `√2`, times the fraction of
directions that `U_p` sweeps (a step of the proof of (1.2)). -/
def U_volume : Prop :=
  ∀ D : PeriodicSet, ∀ p ∈ D.X, volume.real (Uset D.X p) = 2 * π ^ 2 * dirFrac p (Uset D.X p)

/-- The summation in the proof of (1.2): Lemma 2.2, Lemma 2.3, Proposition 2.9 and Theorem 2.4
give the volume inequality (1.2) for periodic packing sets. -/
def Summation : Prop :=
  LemSites → LemFlag → PropPartition → ThmFlags → EqVolume

end D4Packing.Voronoi.StatedOnly
