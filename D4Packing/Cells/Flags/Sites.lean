/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cells.Flags.Orders

/-!
# Lemma 2.2: sites on a small sphere

The statement of Lemma 2.2 as a proposition `LemSites` (proved as `lem_sites`), and its first
consequence: a set of at least two sites at distance less than `√2` from a point of their affine
span is a face in the sense of Lemma 2.6. A finite set `S` of sites is an injective family
`v : ι → ℝ⁴`.
-/

namespace D4Packing.CellBounds

open Real Finset

/-- A packing set: the set of centers of a packing of unit balls, so that `|x − y| ≥ 2` for distinct
`x, y ∈ X`. -/
def PackingSet (X : Set V4) : Prop := ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2 ≤ dist x y

/-- `q` is a circumcenter of the family `u` in its affine span: `q` lies in the span and is at
distance `ρ` from every point of `u`. -/
def IsCircum {κ : Type} (u : κ → V4) (q : V4) (ρ : ℝ) : Prop :=
  q ∈ affineSpan ℝ (Set.range u) ∧ ∀ i, dist (u i) q = ρ

/-- **Lemma 2.2.** Let `S ⊂ X` be a set of at least two sites lying on a sphere of radius `r < √2`
about a point `o`. Then: (a) `⟨x − o, y − o⟩ ≤ r² − 2 < 0` for distinct `x, y ∈ S`; (b) `S` is
affinely independent, so `|S| ≤ 5`; (c) the circumcenter `q` of `S` in its affine span is the
orthogonal projection of `o` onto that span, the products `⟨x − q, y − q⟩` for distinct `x, y ∈ S`
are negative, and `q` has positive barycentric coordinates with respect to `S`; (d) every nonempty
proper subset of `S` has a strictly smaller circumradius than `S`; (e) every site `p ∈ X ∖ S` is
farther from `q` than the sites of `S` are. (Here `S` is an injective family `v`; in (c) the
projection is written as `o − q` orthogonal to the direction of the span, and the circumcenter in
the span is unique; in (d) a proper subset is a nonempty `T ⊊ ι` with any circumcenter in its
span.) -/
def LemSites : Prop :=
  ∀ (ι : Type) [Fintype ι] (X : Set V4) (v : ι → V4), PackingSet X → Function.Injective v →
  (∀ i, v i ∈ X) → 2 ≤ Fintype.card ι →
  ∀ (o : V4) (r : ℝ), r < √2 → (∀ i, dist (v i) o = r) →
    -- (a)
    (∀ i j, i ≠ j → inner ℝ (v i - o) (v j - o) ≤ r ^ 2 - 2 ∧ r ^ 2 - 2 < 0) ∧
    -- (b)
    (AffineIndependent ℝ v ∧ Fintype.card ι ≤ 5) ∧
    -- (c)
    (∃ q ρ, IsCircum v q ρ ∧
      (∀ w ∈ (affineSpan ℝ (Set.range v)).direction, inner ℝ (o - q) w = 0) ∧
      (∀ q' ρ', IsCircum v q' ρ' → q' = q) ∧
      (∀ i j, i ≠ j → inner ℝ (v i - q) (v j - q) < 0) ∧
      ∃ β : ι → ℝ, (∀ i, 0 < β i) ∧ ∑ i, β i = 1 ∧ ∑ i, β i • v i = q) ∧
    -- (d)
    (∀ q ρ, IsCircum v q ρ → ∀ T : Set ι, T.Nonempty → T ≠ Set.univ →
      ∀ q' ρ', IsCircum (fun i : T => v i) q' ρ' → ρ' < ρ) ∧
    -- (e)
    (∀ q ρ, IsCircum v q ρ → ∀ z ∈ X, z ∉ Set.range v → ρ < dist z q)

/-- By Lemma 2.2 (b), a set of at least two sites of a packing set at distance `r < √2` from a point
`q` of their affine span is a face in the sense of Lemma 2.6, with squared circumradius `r²`. -/
theorem face_of_small (hsites : LemSites) {ι : Type} [Fintype ι] {X : Set V4} {v : ι → V4}
    (hX : PackingSet X) (hinj : Function.Injective v) (hvX : ∀ i, v i ∈ X) (h2 : 2 ≤ Fintype.card ι)
    {q : V4} {r : ℝ} (hq : q ∈ affineSpan ℝ (Set.range v)) (hr : r < √2) (hd : ∀ i,
        dist (v i) q = r) :
    Face v q (r ^ 2) := by
  obtain ⟨-, ⟨hind, -⟩, -⟩ := hsites ι X v hX hinj hvX h2 q r hr hd
  have hr0 : 0 ≤ r := by
    have : 0 < Fintype.card ι := by omega
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp this
    rw [← hd i]; exact dist_nonneg
  refine ⟨?_, hind, hq, ?_, ?_⟩
  · intro i j hij
    exact hX (v i) (hvX i) (v j) (hvX j) (fun e => hij (hinj e))
  · intro i; rw [← dist_eq_norm, hd i]
  · have : r ^ 2 < √2 ^ 2 := by gcongr
    rwa [Real.sq_sqrt (by norm_num)] at this

end D4Packing.CellBounds
