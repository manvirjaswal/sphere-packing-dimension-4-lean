/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib.Analysis.Normed.Affine.AddTorsor
import D4Packing.Voronoi.Frac

/-!
# Proposition 2.9: the faces cover the directions at a midpoint

Half of clause 7 of `StatedOnly.PropPartition`, from Lemma 2.2: for sites `p ≠ p'` with
`|p − p'| < 2√2` and every nonzero direction `w` orthogonal to `p' − p`, some ray from the midpoint
`m` of `pp'` in the direction `w` enters the face opposite `x₀` of a flag of an order
`x₀ = p, x₁ = p', …`. The proof is the recursion within the facet of `p` and `p'` in the proof of
Proposition 2.9, started at `m`: the first step is the exit lemma for the set `{p, p'}` from `m` in
the direction `w` (the ray leaves `m` into the facet, since every other site is strictly farther
from `m` by Lemma 2.2 (e)); the later steps are those of `walk_step`, keeping track of the convex
hull of the circumcenters `q₁, …` only (not of `x₀`).
-/

namespace D4Packing.Voronoi

open MeasureTheory Metric Set Real D4Packing.CellBounds D4Packing.PackingBounds

variable {X : Set E4}

theorem cc_pre_mem_face {k : ℕ} (x : Fin (k + 1) → E4) (a : E4) (hk : k ≤ 4) {j : ℕ}
    (hj1 : 1 ≤ j) (hj : j ≤ k) : cc (pre x j) ∈ flagFace x a := by
  have e : cc (pre x j) = qI x a j := by simp only [qI, hj, ↓reduceIte]
  rw [e]
  unfold flagFace
  apply subset_convexHull
  have hj4 : j ≤ 4 := hj.trans hk
  interval_cases j <;> simp

theorem apex_mem_face {k : ℕ} (x : Fin (k + 1) → E4) (a : E4) (hk : k < 4) : a ∈ flagFace x a := by
  have e : qI x a 4 = a := by simp only [qI, show ¬ 4 ≤ k by omega, ↓reduceIte]
  unfold flagFace
  apply subset_convexHull
  rw [e]
  simp

theorem ext1_one {k : ℕ} (x : Fin (k + 1) → E4) (z : E4) (hk : 1 ≤ k) : ext1 x z 1 = x 1 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have e : (1 : Fin (k' + 1 + 1 + 1)) = Fin.castSucc (1 : Fin (k' + 1 + 1)) := Fin.ext (by simp)
  rw [e, ext1_castSucc]

/-- The state of the recursion in the facet after `i ≥ 1` steps: an order `x₀ = p, x₁ = p', …, x_i`
and a point `w` in the cells of all its sites within distance `√2` of `p`, with `y` in the convex
hull of `w` and the circumcenters `q₁, …, q_{i-1}`. -/
def LvlF (X : Set E4) (p p' y : E4) (i : ℕ) : Prop :=
  ∃ (x : Fin (i + 1) → E4) (w : E4), Chain X x ∧ x 0 = p ∧ x 1 = p' ∧
    (∀ j, w ∈ voronoiCell X (x j)) ∧ ‖w - p‖ ^ 2 ≤ 2 ∧
    y ∈ convexHull ℝ (insert w {q | ∃ j, 1 ≤ j ∧ j < i ∧ cc (pre x j) = q})

/-- `y` lies in the faces opposite `x₀` of the flags of an order `p, p', …`. -/
def DoneF (X : Set E4) (p p' y : E4) : Prop :=
  ∃ a : OrdAll X p, a.2.1 1 = p' ∧ y ∈ pieceFace X a.2.1

theorem lvlF_step (hsites : LemSites) (hX : PackingSet X) {p p' y : E4} {i : ℕ} (hi1 : 1 ≤ i)
    (hi : i ≤ 3) (h : LvlF X p p' y i) : DoneF X p p' y ∨ LvlF X p p' y (i + 1) := by
  obtain ⟨x, w, hc, hx0, hx1, hw, hw2, hy⟩ := h
  rw [← hx0] at hw2
  rcases walk_step hsites hX hc hw hw2 hi with ⟨e, he, hseg⟩ | ⟨z, w', hc', hw', hw2', hseg⟩
  · left
    have hqk : cc (range x) ∈ flagFace x (apex x e) := by
      rw [← pre_self]
      exact cc_pre_mem_face x _ (by omega) hi1 le_rfl
    have hfl : y ∈ flagFace x (apex x e) := by
      refine convexHull_min ?_ (convex_convexHull ℝ _) hy
      rintro v (rfl | ⟨j, hj1, hj, rfl⟩)
      · exact (convex_convexHull ℝ _).segment_subset hqk (apex_mem_face x _ (by omega)) hseg
      · exact cc_pre_mem_face x _ (by omega) hj1 (by omega)
    refine ⟨⟨i, x, hc.smallSet hsites hX hi1, hx0⟩, hx1, ?_⟩
    show y ∈ pieceFace X x
    unfold pieceFace
    rw [ite_eq_right (by omega)]
    exact mem_iUnion₂.2 ⟨e, he, hfl⟩
  · right
    refine ⟨ext1 x z, w', hc', by rw [ext1_zero]; exact hx0, by rw [ext1_one x z hi1]; exact hx1,
      hw', by rw [← hx0]; exact hw2', ?_⟩
    refine convexHull_min ?_ (convex_convexHull ℝ _) hy
    have hqk : cc (range x) ∈
        convexHull ℝ (insert w' {q | ∃ j, 1 ≤ j ∧ j < i + 1 ∧ cc (pre (ext1 x z) j) = q}) :=
      subset_convexHull ℝ _ (mem_insert_of_mem _
        ⟨i, hi1, by omega, by rw [pre_ext1 x z le_rfl, pre_self]⟩)
    rintro v (rfl | ⟨j, hj1, hj, rfl⟩)
    · exact (convex_convexHull ℝ _).segment_subset hqk
        (subset_convexHull ℝ _ (mem_insert _ _)) hseg
    · exact subset_convexHull ℝ _ (mem_insert_of_mem _
        ⟨j, hj1, by omega, by rw [pre_ext1 x z (by omega)]⟩)

theorem lvlF_four (hsites : LemSites) (hX : PackingSet X) {p p' y : E4} (h : LvlF X p p' y 4) :
    DoneF X p p' y := by
  obtain ⟨x, w, hc, hx0, hx1, hw, hw2, hy⟩ := h
  have hwq : w = cc (range x) := eq_cc_of_five hsites hX hc hw
  refine ⟨⟨4, x, hc.smallSet hsites hX (by norm_num), hx0⟩, hx1, ?_⟩
  show y ∈ pieceFace X x
  unfold pieceFace
  rw [ite_eq_left rfl]
  refine convexHull_min ?_ (convex_convexHull ℝ _) hy
  rintro v (rfl | ⟨j, hj1, hj, rfl⟩)
  · rw [hwq, ← pre_self]
    exact cc_pre_mem_face x 0 le_rfl (by norm_num) le_rfl
  · exact cc_pre_mem_face x 0 le_rfl hj1 (by omega)

theorem lvlF_two (hsites : LemSites) (hX : PackingSet X) {p p' y : E4} (h : LvlF X p p' y 2) :
    DoneF X p p' y := by
  rcases lvlF_step hsites hX (by norm_num) (by norm_num) h with h | h3
  · exact h
  rcases lvlF_step hsites hX (by norm_num) (by norm_num) h3 with h | h4
  · exact h
  exact lvlF_four hsites hX h4

/-! ### The pair `{p, p'}` -/

/-- The order `p, p'`. -/
def pr2 (p p' : E4) : Fin (1 + 1) → E4 := ![p, p']

theorem range_pr2 (p p' : E4) : range (pr2 p p') = {p, p'} := by
  ext y
  simp only [mem_range, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

theorem circ_pair (p p' : E4) :
    Circ ({p, p'} : Set E4) (midpoint ℝ p p') (‖p - midpoint ℝ p p'‖ ^ 2) := by
  refine ⟨AffineMap.lineMap_mem_affineSpan_pair _ _ _, ?_⟩
  rintro y (rfl | rfl)
  · rfl
  · rw [← dist_eq_norm, ← dist_eq_norm, dist_left_midpoint_eq_dist_right_midpoint]

theorem cc_pair (p p' : E4) : cc ({p, p'} : Set E4) = midpoint ℝ p p' := (circ_pair p p').cc_eq

theorem dist_midpoint_lt (p p' : E4) (hd : dist p p' < 2 * √2) :
    dist p (midpoint ℝ p p') < √2 := by
  rw [dist_left_midpoint, Real.norm_two]
  linarith

theorem good_pair (hsites : LemSites) (hX : PackingSet X) {p p' : E4} (hp : p ∈ X) (hp' : p' ∈ X)
    (hne : p' ≠ p) (hd : dist p p' < 2 * √2) : Good X ({p, p'} : Set E4) := by
  refine good_of_sphere hsites hX ?_ (toFinite _) (mem_insert p _) (mem_insert_of_mem p rfl)
    (Ne.symm hne) (o := midpoint ℝ p p') (dist_midpoint_lt p p' hd) ?_
  · rintro y (rfl | rfl)
    · exact hp
    · exact hp'
  · rintro y (rfl | rfl)
    · rfl
    · exact (dist_left_midpoint_eq_dist_right_midpoint _ _).symm

theorem chain_pr2 (_hX : PackingSet X) {p p' : E4} (hp : p ∈ X) (hp' : p' ∈ X)
    (hne : p' ≠ p) (hd : dist p p' < 2 * √2) : Chain X (pr2 p p') := by
  refine ⟨?_, ?_, midpoint ℝ p p', dist p (midpoint ℝ p p'), dist_midpoint_lt p p' hd, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij.symm hne
    · exact absurd hij hne
    · rfl
  · intro i
    fin_cases i
    · exact hp
    · exact hp'
  · intro i
    fin_cases i
    · rfl
    · exact (dist_left_midpoint_eq_dist_right_midpoint p p').symm

/-- Half of clause 7 of `StatedOnly.PropPartition`, from Lemma 2.2: every nonzero direction `w` at
the midpoint `m` of `pp'` orthogonal to `p' − p` enters the faces opposite `x₀` of the flags of an
order `p, p', …`. -/
theorem face_cover (hsites : LemSites) (hX : PackingSet X) {p p' : E4} (hp : p ∈ X) (hp' : p' ∈ X)
    (hne : p' ≠ p) (hd : dist p p' < 2 * √2) {w : E4} (hw0 : w ≠ 0)
    (hwo : inner ℝ w (p' - p) = 0) :
    ∃ t : ℝ, 0 < t ∧ DoneF X p p' (midpoint ℝ p p' + t • w) := by
  set T : Set E4 := {p, p'} with hT
  have G : Good X T := good_pair hsites hX hp hp' hne hd
  have hpT : p ∈ T := mem_insert p _
  have hcc : cc T = midpoint ℝ p p' := cc_pair p p'
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  set u : E4 := ‖w‖⁻¹ • w with hu
  have hu1 : ‖u‖ = 1 := by rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hu2 : ∀ v ∈ vectorSpan ℝ T, inner ℝ u v = 0 := by
    intro v hv
    rw [hT, vectorSpan_pair, Submodule.mem_span_singleton] at hv
    obtain ⟨c, rfl⟩ := hv
    have e : p -ᵥ p' = -(p' - p) := by rw [vsub_eq_sub, neg_sub]
    rw [e, hu, real_inner_smul_left, real_inner_smul_right, inner_neg_right, hwo]
    simp
  have htw : ∀ t : ℝ, t • u = (t / ‖w‖) • w := fun t => by
    rw [hu, smul_smul, div_eq_mul_inv]
  have hw' : cc T + (0 : ℝ) • u ∈ voronoiCell X p := by
    rw [zero_smul, add_zero]
    exact cc_mem_voronoiCell G hpT
  have hw2' : ‖cc T + (0 : ℝ) • u - p‖ ^ 2 ≤ 2 := by
    rw [zero_smul, add_zero, norm_sub_rev, G.circ.2 p hpT]
    exact G.lt2.le
  have hrT : range (pr2 p p') = T := range_pr2 p p'
  have hpre1 : pre (pr2 p p') 1 = T := by rw [pre_self, hrT]
  have hc2 := chain_pr2 hX hp hp' hne hd
  rcases walk_core hX G hpT hu1 hu2 hw' hw2' with ⟨-, h2⟩ | ⟨z, hz, hzT, τ, hτ, hcells, hcz, hlt⟩
  · -- the apex in the direction `u` lies in both cells: the order `p, p'` with this apex
    have hs2 : cr2 T < 2 := G.lt2
    have hρ : 0 < √(2 - cr2 T) := Real.sqrt_pos.2 (by linarith)
    have hap : apex (pr2 p p') u = cc T + √(2 - cr2 T) • u := by
      unfold apex
      simp only [qI, sI, le_refl, ↓reduceIte, hpre1]
    have hdir : u ∈ apexDirs X (pr2 p p') := by
      refine ⟨⟨hu1, ?_⟩, fun i => ?_⟩
      · rw [direction_affineSpan, hrT]
        exact hu2
      · rw [hap]
        exact h2 _ (by rw [← hrT]; exact mem_range_self i)
    refine ⟨√(2 - cr2 T) / ‖w‖, div_pos hρ hn,
      ⟨⟨1, pr2 p p', hc2.smallSet hsites hX le_rfl, rfl⟩, rfl, ?_⟩⟩
    show _ ∈ pieceFace X (pr2 p p')
    unfold pieceFace
    rw [ite_eq_right (by norm_num)]
    refine mem_iUnion₂.2 ⟨u, hdir, ?_⟩
    rw [← htw, ← hcc, ← hap]
    exact apex_mem_face _ _ (by norm_num)
  · -- the ray leaves `m` at once into the cell of a further site `z`
    have hτ0 : 0 < τ := by
      rcases hτ.lt_or_eq with h | h
      · exact h
      · exfalso
        rw [← h, zero_smul, add_zero] at hcz
        have h1 := (mem_voronoiCell_iff_sq.1 hcz) p hp
        have h2 := G.far z hz hzT
        rw [norm_sub_rev (cc T) p, G.circ.2 p hpT] at h1
        have h3 : ‖cc T - z‖ ^ 2 = ‖z - cc T‖ ^ 2 := by rw [norm_sub_rev]
        linarith
    refine ⟨τ / ‖w‖, div_pos hτ0 hn, lvlF_two hsites hX ?_⟩
    have hzr : z ∉ range (pr2 p p') := by rw [hrT]; exact hzT
    have hcells' : ∀ j, cc T + τ • u ∈ voronoiCell X (ext1 (pr2 p p') z j) := by
      intro j
      refine Fin.lastCases
        (motive := fun j => cc T + τ • u ∈ voronoiCell X (ext1 (pr2 p p') z j)) ?_ ?_ j
      · rw [ext1_last]
        exact hcz
      · intro l
        rw [ext1_castSucc]
        exact hcells _ (by rw [← hrT]; exact mem_range_self l)
    refine ⟨ext1 (pr2 p p') z, cc T + τ • u, ?_, by rw [ext1_zero]; rfl,
      by rw [ext1_one _ z le_rfl]; rfl, hcells', ?_, ?_⟩
    · refine chain_of_cells (ext1_injective _ z hc2.inj hzr) ?_ hcells' ?_
      · intro j
        refine Fin.lastCases (motive := fun j => ext1 (pr2 p p') z j ∈ X) ?_ ?_ j
        · rw [ext1_last]
          exact hz
        · intro l
          rw [ext1_castSucc]
          exact hc2.mem l
      · rw [ext1_zero]
        exact hlt p hpT
    · rw [norm_sub_rev]
      exact (hlt p hpT).le
    · rw [← htw, ← hcc]
      exact subset_convexHull ℝ _ (mem_insert _ _)

end D4Packing.Voronoi
