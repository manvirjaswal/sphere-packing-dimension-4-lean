/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Voronoi.Contain

/-!
# Following a ray inside a Voronoi cell

The exit lemma, and one step of the recursion in the proof of Proposition 2.9: from the
circumcenter of a set of sites, in a direction orthogonal to its span, until the sphere of radius
`√2` or a further site is met.
-/

namespace D4Packing.Voronoi

open MeasureTheory Metric Set Real D4Packing.CellBounds D4Packing.PackingBounds

/-- Along a line, the difference of the squared distances to two points is an affine function. -/
theorem sq_sub_line (c u z p : E4) (t : ℝ) :
    ‖c + t • u - z‖ ^ 2 - ‖c + t • u - p‖ ^ 2
      = (‖c - z‖ ^ 2 - ‖c - p‖ ^ 2) - 2 * t * inner ℝ u (z - p) := by
  have e1 := bis_eq (c + t • u) p z
  have e2 := bis_eq c p z
  rw [inner_add_left, real_inner_smul_left] at e1
  linarith

/-- A point between two points of a convex set on a line lies in the set. -/
theorem line_mem_of_convex {S : Set E4} (hS : Convex ℝ S) {q u : E4} {t τ : ℝ} (h0 : 0 ≤ t)
    (ht : t ≤ τ) (hq : q ∈ S) (hw : q + τ • u ∈ S) : q + t • u ∈ S := by
  rcases (h0.trans ht).eq_or_lt with h | h
  · have : t = 0 := le_antisymm (ht.trans h.symm.le) h0
    rw [this, zero_smul, add_zero]
    exact hq
  · have h3 : t / τ * τ = t := div_mul_cancel₀ t h.ne'
    have e : q + t • u = (1 - t / τ) • q + (t / τ) • (q + τ • u) := by
      rw [smul_add, smul_smul, h3]
      module
    rw [e]
    exact hS hq hw (by rw [sub_nonneg, div_le_one h]; exact ht) (by positivity) (by ring)

/-- The exit lemma: if a ray starts in the cell of `p` and its point at parameter `R` is outside,
then at some parameter `τ < R` the ray is still in the cell and meets the bisector of `p` and a
site `z` towards which it moves. -/
theorem exists_exit {X : Set E4} (hX : PackingSet X) {p c u : E4} (hc : c ∈ voronoiCell X p)
    {R : ℝ} (hR : 0 ≤ R) (hout : c + R • u ∉ voronoiCell X p) :
    ∃ τ z, 0 ≤ τ ∧ τ < R ∧ z ∈ X ∧ 0 < inner ℝ u (z - p) ∧ c + τ • u ∈ voronoiCell X p ∧
      ‖c + τ • u - z‖ ^ 2 = ‖c + τ • u - p‖ ^ 2 := by
  classical
  let G : E4 → ℝ := fun z => ‖c - z‖ ^ 2 - ‖c - p‖ ^ 2
  let A : E4 → ℝ := fun z => inner ℝ u (z - p)
  have hline : ∀ (t : ℝ) (z : E4),
      ‖c + t • u - z‖ ^ 2 - ‖c + t • u - p‖ ^ 2 = G z - 2 * t * A z :=
    fun t z => sq_sub_line c u z p t
  have hG0 : ∀ z ∈ X, 0 ≤ G z := by
    intro z hz
    have := (mem_voronoiCell_iff_sq.1 hc) z hz
    show 0 ≤ ‖c - z‖ ^ 2 - ‖c - p‖ ^ 2
    linarith
  have hfin : (X ∩ closedBall (c + R • u) ‖c + R • u - p‖).Finite :=
    finite_inter_closedBall_of_sep (by norm_num : (0 : ℝ) < 2) hX _ _
  let B : Set E4 := {z | z ∈ X ∧ G z - 2 * R * A z < 0}
  have hBfin : B.Finite := by
    refine hfin.subset ?_
    rintro z ⟨hz, hlt⟩
    refine ⟨hz, ?_⟩
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    have h1 := hline R z
    have h2 : ‖c + R • u - z‖ ^ 2 ≤ ‖c + R • u - p‖ ^ 2 := by linarith
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h2 (norm_nonneg _))
  have hBne : B.Nonempty := by
    by_contra hne
    apply hout
    rw [mem_voronoiCell_iff_sq]
    intro z hz
    have h1 : ¬ (G z - 2 * R * A z < 0) := fun h => hne ⟨z, hz, h⟩
    have h2 := hline R z
    linarith
  have hApos : ∀ z ∈ B, 0 < A z := by
    rintro z ⟨hz, hlt⟩
    have h1 := hG0 z hz
    by_contra hA0
    have h2 := mul_nonneg hR (neg_nonneg.2 (not_lt.1 hA0))
    linarith
  obtain ⟨z0, hz0, hmin⟩ := Set.exists_min_image B (fun z => G z / (2 * A z)) hBfin hBne
  have hA0 := hApos z0 hz0
  have hτ0 : 0 ≤ G z0 / (2 * A z0) := div_nonneg (hG0 z0 hz0.1) (by positivity)
  have hτA : 2 * (G z0 / (2 * A z0)) * A z0 = G z0 := by field_simp
  have hτR : G z0 / (2 * A z0) < R := by
    have h1 : G z0 - 2 * R * A z0 < 0 := hz0.2
    by_contra h
    have h2 := mul_le_mul_of_nonneg_right (not_lt.1 h) hA0.le
    linarith
  refine ⟨G z0 / (2 * A z0), z0, hτ0, hτR, hz0.1, hA0, ?_, ?_⟩
  · rw [mem_voronoiCell_iff_sq]
    intro z hz
    have h1 := hline (G z0 / (2 * A z0)) z
    suffices h : 0 ≤ G z - 2 * (G z0 / (2 * A z0)) * A z by linarith
    by_cases hzB : z ∈ B
    · have hAz := hApos z hzB
      have h2 : G z0 / (2 * A z0) ≤ G z / (2 * A z) := hmin z hzB
      rw [le_div_iff₀ (by positivity)] at h2
      linarith
    · have h2 : 0 ≤ G z - 2 * R * A z := not_lt.1 fun h => hzB ⟨hz, h⟩
      have h3 := hG0 z hz
      by_cases hAz : A z ≤ 0
      · have h4 := mul_nonneg hτ0 (neg_nonneg.2 hAz)
        linarith
      · have h4 := mul_le_mul_of_nonneg_right hτR.le (not_le.1 hAz).le
        linarith
  · have h1 := hline (G z0 / (2 * A z0)) z0
    linarith

/-- One step of the recursion in the proof of Proposition 2.9. Let `T` be a set of sites with
`Good X T` containing `p`, `u` a unit vector orthogonal to its span, and let `q_T + t₀ u` lie in the
cell of `p` within distance `√2` of `p`. Then either the apex `q_T + √(2 − r_T²) u` lies in the
cells of all sites of `T`, or the ray leaves these cells earlier, at a point `q_T + τ u` with
`t₀ ≤ τ` that lies in the cell of a site outside `T` and at distance less than `√2` from the sites
of `T`. -/
theorem walk_core {X : Set E4} (hX : PackingSet X) {T : Set E4} (G : Good X T) {p : E4}
    (hp : p ∈ T) {u : E4} (hu1 : ‖u‖ = 1) (hu2 : ∀ v ∈ vectorSpan ℝ T, inner ℝ u v = 0) {t0 : ℝ}
    (hw : cc T + t0 • u ∈ voronoiCell X p) (hw2 : ‖cc T + t0 • u - p‖ ^ 2 ≤ 2) :
    (t0 ≤ √(2 - cr2 T) ∧ ∀ t ∈ T, cc T + √(2 - cr2 T) • u ∈ voronoiCell X t) ∨
    (∃ z ∈ X, z ∉ T ∧ ∃ τ : ℝ, t0 ≤ τ ∧ (∀ t ∈ T, cc T + τ • u ∈ voronoiCell X t) ∧
      cc T + τ • u ∈ voronoiCell X z ∧ ∀ t ∈ T, ‖t - (cc T + τ • u)‖ ^ 2 < 2) := by
  have F1 : ∀ t ∈ T, ∀ r : ℝ, ‖t - (cc T + r • u)‖ ^ 2 = cr2 T + r ^ 2 := by
    intro t ht r
    have hv : t - cc T ∈ vectorSpan ℝ T := by
      have := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ T ht) G.circ.1
      rwa [direction_affineSpan] at this
    have h0 : inner ℝ (t - cc T) u = 0 := by rw [real_inner_comm]; exact hu2 _ hv
    have h3 : ‖r • u‖ ^ 2 = r ^ 2 := by rw [norm_smul, hu1, mul_one, Real.norm_eq_abs, sq_abs]
    have e1 : t - (cc T + r • u) = (t - cc T) - r • u := by abel
    rw [e1, norm_sub_sq_real, inner_smul_right, h0, G.circ.2 t ht, h3]
    ring
  have F2 : ∀ r : ℝ, cc T + r • u ∈ voronoiCell X p → ∀ t ∈ T, cc T + r • u ∈ voronoiCell X t := by
    intro r h t ht
    rw [mem_voronoiCell_iff_sq] at h ⊢
    intro z hz
    have h1 := h z hz
    rw [norm_sub_rev _ p, F1 p hp r] at h1
    rw [norm_sub_rev _ t, F1 t ht r]
    exact h1
  have hρ : (0 : ℝ) ≤ 2 - cr2 T := by linarith [G.lt2]
  have hρ2 : √(2 - cr2 T) ^ 2 = 2 - cr2 T := Real.sq_sqrt hρ
  have ht0ρ : t0 ≤ √(2 - cr2 T) := by
    have h1 := hw2
    rw [norm_sub_rev _ p, F1 p hp t0] at h1
    have h2 : t0 ^ 2 ≤ √(2 - cr2 T) ^ 2 := by rw [hρ2]; linarith
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h2 (Real.sqrt_nonneg _))
  by_cases hA : cc T + √(2 - cr2 T) • u ∈ voronoiCell X p
  · exact Or.inl ⟨ht0ρ, F2 _ hA⟩
  · right
    have hcp : cc T ∈ voronoiCell X p := cc_mem_voronoiCell G hp
    obtain ⟨τ, z, hτ0, hτρ, hz, hAz, hcell, heq⟩ := exists_exit hX hcp (Real.sqrt_nonneg _) hA
    have hzT : z ∉ T := by
      intro hzT
      have hv : z - p ∈ vectorSpan ℝ T := vsub_mem_vectorSpan ℝ hzT hp
      rw [hu2 _ hv] at hAz
      exact lt_irrefl _ hAz
    have ht0τ : t0 ≤ τ := by
      have h1 := sq_sub_line (cc T) u z p t0
      have h2 := sq_sub_line (cc T) u z p τ
      have h3 := (mem_voronoiCell_iff_sq.1 hw) z hz
      by_contra h
      have h4 := mul_lt_mul_of_pos_right (not_le.1 h) hAz
      linarith
    refine ⟨z, hz, hzT, τ, ht0τ, F2 τ hcell, ?_, ?_⟩
    · rw [mem_voronoiCell_iff_sq] at hcell ⊢
      intro z' hz'
      rw [heq]
      exact hcell z' hz'
    · intro t ht
      rw [F1 t ht τ]
      have h1 := mul_self_lt_mul_self hτ0 hτρ
      rw [← sq, ← sq, hρ2] at h1
      linarith

end D4Packing.Voronoi
