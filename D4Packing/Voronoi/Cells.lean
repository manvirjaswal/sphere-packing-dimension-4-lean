/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib.Geometry.Euclidean.PerpBisector
import D4Packing.StatementDefs

/-!
# Voronoi cells, and the cells of a period as a fundamental domain

Voronoi cells of a set of sites in a metric space, and the facts behind the last sentence of
Proposition 2.9: a cell is closed; the cells of two distinct sites meet inside their bisector, a
null set; the cells of a nonempty set with mutual distances at least `ε > 0` cover a proper
space; and the cells of the sites of a period form a fundamental domain of the period lattice, so
that their volumes add up to its covolume.
-/

namespace D4Packing.Voronoi

open MeasureTheory Metric Set
open scoped Pointwise

section Metric

variable {E : Type*} [PseudoMetricSpace E]

/-- The Voronoi cell of `p` with respect to the set of sites `X`: the points that are at least as
close to `p` as to every site of `X`. -/
def voronoiCell (X : Set E) (p : E) : Set E := {y | ∀ x ∈ X, dist y p ≤ dist y x}

theorem mem_voronoiCell {X : Set E} {p y : E} :
    y ∈ voronoiCell X p ↔ ∀ x ∈ X, dist y p ≤ dist y x := Iff.rfl

theorem self_mem_voronoiCell (X : Set E) (p : E) : p ∈ voronoiCell X p := by
  intro x _
  simp

theorem isClosed_voronoiCell (X : Set E) (p : E) : IsClosed (voronoiCell X p) := by
  have h : voronoiCell X p = ⋂ x ∈ X, {y | dist y p ≤ dist y x} := by
    ext y; simp [voronoiCell]
  rw [h]
  exact isClosed_biInter fun x _ => isClosed_le (by fun_prop) (by fun_prop)

/-- Two cells of sites of `X` meet inside the bisector of the two sites. -/
theorem voronoiCell_inter_subset {X : Set E} {p q : E} (hp : p ∈ X) (hq : q ∈ X) :
    voronoiCell X p ∩ voronoiCell X q ⊆ {y | dist y p = dist y q} := by
  rintro y ⟨h1, h2⟩
  exact le_antisymm (h1 q hq) (h2 p hp)

theorem finite_inter_closedBall_of_sep [ProperSpace E] {X : Set E} {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ε ≤ dist x y) (c : E) (R : ℝ) :
    (X ∩ closedBall c R).Finite := by
  obtain ⟨t, ht, hcov⟩ :=
    Metric.totallyBounded_iff.1 (isCompact_closedBall c R).totallyBounded (ε / 2) (by positivity)
  have hsub : X ∩ closedBall c R ⊆ ⋃ z ∈ t, (X ∩ ball z (ε / 2)) := by
    rintro x ⟨hxX, hxB⟩
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hcov hxB)
    exact mem_iUnion₂.2 ⟨z, hz, hxX, hxz⟩
  refine (ht.biUnion fun z _ => Set.Subsingleton.finite ?_).subset hsub
  rintro a ⟨haX, haz⟩ b ⟨hbX, hbz⟩
  by_contra hab
  have h1 := hsep a haX b hbX hab
  have h2 : dist a b < ε / 2 + ε / 2 :=
    (dist_triangle_right a b z).trans_lt (add_lt_add (mem_ball.1 haz) (mem_ball.1 hbz))
  linarith

/-- The Voronoi cells of a nonempty set with mutual distances at least `ε > 0` cover a proper
space. -/
theorem exists_mem_voronoiCell [ProperSpace E] {X : Set E} {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ε ≤ dist x y) (hne : X.Nonempty) (y : E) :
    ∃ x ∈ X, y ∈ voronoiCell X x := by
  obtain ⟨x0, hx0⟩ := hne
  have hfin := finite_inter_closedBall_of_sep hε hsep y (dist x0 y)
  obtain ⟨a, ⟨haX, -⟩, hmin⟩ :=
    Set.exists_min_image _ (fun x => dist y x) hfin ⟨x0, hx0, mem_closedBall.2 le_rfl⟩
  refine ⟨a, haX, fun x hx => ?_⟩
  by_cases hxB : x ∈ closedBall y (dist x0 y)
  · exact hmin x ⟨hx, hxB⟩
  · have h1 : dist x0 y < dist x y := not_le.1 fun h => hxB (mem_closedBall.2 h)
    have h2 := hmin x0 ⟨hx0, mem_closedBall.2 le_rfl⟩
    have h3 : dist y a ≤ dist y x0 := h2
    rw [dist_comm y x0] at h3
    rw [dist_comm y x]
    exact h3.trans h1.le

end Metric

section Group

variable {E : Type*} [SeminormedAddCommGroup E]

/-- If the set of sites is invariant under the translation by `-v`, then translating a point and a
site by `v` keeps the point in the cell of the site. -/
theorem add_mem_voronoiCell {X : Set E} {p y v : E} (hX : ∀ x ∈ X, -v + x ∈ X)
    (h : y ∈ voronoiCell X p) : v + y ∈ voronoiCell X (v + p) := by
  intro x hx
  have h1 := h (-v + x) (hX x hx)
  have h2 : dist (v + y) x = dist y (-v + x) := by
    rw [← dist_add_left v y (-v + x), add_neg_cancel_left]
  rw [dist_add_left, h2]
  exact h1

end Group

section Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The bisector of two distinct points is a null set for every Haar measure. -/
theorem measure_bisector (μ : Measure E) [μ.IsAddHaarMeasure] {p q : E} (h : p ≠ q) :
    μ {y : E | dist y p = dist y q} = 0 := by
  have h1 : {y : E | dist y p = dist y q} = (AffineSubspace.perpBisector p q : Set E) := by
    ext y
    simp [AffineSubspace.mem_perpBisector_iff_dist_eq]
  rw [h1]
  exact Measure.addHaar_affineSubspace μ _ (by simpa [AffineSubspace.perpBisector_eq_top] using h)

theorem aedisjoint_voronoiCell (μ : Measure E) [μ.IsAddHaarMeasure] {X : Set E} {p q : E}
    (hp : p ∈ X) (hq : q ∈ X) (h : p ≠ q) : AEDisjoint μ (voronoiCell X p) (voronoiCell X q) :=
  measure_mono_null (voronoiCell_inter_subset hp hq) (measure_bisector μ h)

/-- The last sentence of Proposition 2.9, for any Haar measure: let `X` be a set with mutual
distances at least `ε > 0`, invariant under the translations of a `ℤ`-submodule `L`, and let the
nonempty finite set `P ⊆ X` contain exactly one site of each class of `X` modulo `L`. Then the union
of the Voronoi cells of the sites of `P` is a fundamental domain of `L`. -/
theorem isAddFundamentalDomain_voronoi (μ : Measure E) [μ.IsAddHaarMeasure] {X : Set E}
    {L : Submodule ℤ E} {P : Finset E} {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ε ≤ dist x y)
    (hinv : ∀ x ∈ X, ∀ v ∈ L, x + v ∈ X)
    (hPX : ∀ p ∈ P, p ∈ X) (hrep : ∀ x ∈ X, ∃! p, p ∈ P ∧ x - p ∈ L) (hne : P.Nonempty) :
    IsAddFundamentalDomain L (⋃ p ∈ P, voronoiCell X p) μ := by
  have hinv' : ∀ v ∈ L, ∀ x ∈ X, -v + x ∈ X := fun v hv x hx => by
    rw [add_comm]; exact hinv x hx (-v) (L.neg_mem hv)
  have hmove : ∀ (g : L) (y : E), y ∈ g +ᵥ (⋃ p ∈ P, voronoiCell X p) →
      ∃ p ∈ P, y ∈ voronoiCell X ((g : E) + p) := by
    intro g y hy
    obtain ⟨z, hz, rfl⟩ := Set.mem_vadd_set.1 hy
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 hz
    exact ⟨p, hp, add_mem_voronoiCell (hinv' g g.2) hzp⟩
  refine ⟨?_, ?_, ?_⟩
  · exact (Finset.measurableSet_biUnion P fun p _ =>
      (isClosed_voronoiCell X p).measurableSet).nullMeasurableSet
  · refine Filter.Eventually.of_forall fun y => ?_
    obtain ⟨p0, hp0⟩ := hne
    obtain ⟨x, hx, hy⟩ := exists_mem_voronoiCell hε hsep ⟨p0, hPX p0 hp0⟩ y
    obtain ⟨p, ⟨hp, hxp⟩, -⟩ := hrep x hx
    have hg : p - x ∈ L := by
      have := L.neg_mem hxp
      rwa [neg_sub] at this
    refine ⟨⟨p - x, hg⟩, mem_iUnion₂.2 ⟨p, hp, ?_⟩⟩
    have := add_mem_voronoiCell (v := p - x) (hinv' _ hg) hy
    rwa [sub_add_cancel] at this
  · intro g g' hgg'
    have hsub : (g +ᵥ ⋃ p ∈ P, voronoiCell X p) ∩ (g' +ᵥ ⋃ p ∈ P, voronoiCell X p) ⊆
        ⋃ p ∈ (P : Set E), ⋃ p' ∈ (P :
            Set E), {y | dist y ((g : E) + p) = dist y ((g' : E) + p')} := by
      rintro y ⟨hy, hy'⟩
      obtain ⟨p, hp, hyp⟩ := hmove g y hy
      obtain ⟨p', hp', hyp'⟩ := hmove g' y hy'
      have hX1 : (g : E) + p ∈ X := by rw [add_comm]; exact hinv p (hPX p hp) g g.2
      have hX2 : (g' : E) + p' ∈ X := by rw [add_comm]; exact hinv p' (hPX p' hp') g' g'.2
      exact mem_iUnion₂.2 ⟨p, hp,
          mem_iUnion₂.2 ⟨p', hp', voronoiCell_inter_subset hX1 hX2 ⟨hyp, hyp'⟩⟩⟩
    refine measure_mono_null hsub ?_
    refine (measure_biUnion_null_iff P.countable_toSet).2 fun p hp => ?_
    refine (measure_biUnion_null_iff P.countable_toSet).2 fun p' hp' => ?_
    refine measure_bisector μ fun heq => hgg' ?_
    have hX1 : (g : E) + p ∈ X := by rw [add_comm]; exact hinv p (hPX p hp) g g.2
    obtain ⟨r, -, hr⟩ := hrep _ hX1
    have e1 : p = r := hr p ⟨hp, by simp⟩
    have e2 : p' = r := hr p' ⟨hp', by rw [heq]; simp⟩
    have e3 : p = p' := e1.trans e2.symm
    subst e3
    exact Subtype.ext (add_right_cancel heq)

theorem sum_measure_voronoiCell (μ : Measure E) [μ.IsAddHaarMeasure] {X : Set E} {P : Finset E}
    (hPX : ∀ p ∈ P, p ∈ X) :
    ∑ p ∈ P, μ (voronoiCell X p) = μ (⋃ p ∈ P, voronoiCell X p) := by
  refine (measure_biUnion_finset₀ ?_ fun p _ =>
    (isClosed_voronoiCell X p).measurableSet.nullMeasurableSet).symm
  intro p hp q hq hpq
  exact aedisjoint_voronoiCell μ (hPX p hp) (hPX q hq) hpq

/-- The volumes of the Voronoi cells of the sites of a period add up to the covolume of the period
lattice (the last clause of Proposition 2.9, for any Haar measure). -/
theorem sum_measure_voronoiCell_eq_covolume (μ : Measure E) [μ.IsAddHaarMeasure] {X : Set E}
    {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] {P : Finset E} {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ε ≤ dist x y)
    (hinv : ∀ x ∈ X, ∀ v ∈ L, x + v ∈ X)
    (hPX : ∀ p ∈ P, p ∈ X) (hrep : ∀ x ∈ X, ∃! p, p ∈ P ∧ x - p ∈ L) (hne : P.Nonempty) :
    ∑ p ∈ P, μ (voronoiCell X p) = ENNReal.ofReal (ZLattice.covolume L μ) := by
  have hF := isAddFundamentalDomain_voronoi μ hε hsep hinv hPX hrep hne
  have hcov := ZLattice.covolume_eq_measure_fundamentalDomain L μ hF
  have hpos := ZLattice.covolume_pos L μ
  rw [sum_measure_voronoiCell μ hPX, hcov, Measure.real, ENNReal.ofReal_toReal]
  intro htop
  rw [hcov, Measure.real, htop] at hpos
  simp at hpos

end Measure

end D4Packing.Voronoi
