/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Voronoi.Cells

/-!
# Circumcenters, convexity of Voronoi cells, and two null sets

The circumcenter `cc T` and the squared circumradius `cr2 T` of a set `T` (Section 2.3), Pythagoras
for points equidistant from `T`, the convexity of Voronoi cells, and two null sets used in
Proposition 2.9: a measurable set meeting every line of one direction in at most one point, and the
convex hull of at most `dim` points.
-/

namespace D4Packing.Voronoi

open MeasureTheory Metric Set
open scoped ENNReal

section Circ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `q` is the circumcenter of `T` (a point of its affine span at the same distance from all points
of `T`) and `s` is the squared circumradius. -/
def Circ (T : Set E) (q : E) (s : ℝ) : Prop := q ∈ affineSpan ℝ T ∧ ∀ x ∈ T, ‖x - q‖ ^ 2 = s

/-- Two points at constant distance from the points of `T` differ by a vector orthogonal to the
directions of the affine span of `T`. -/
theorem inner_vectorSpan_sub_eq_zero {T : Set E} {a b : E} {s s' : ℝ}
    (ha : ∀ x ∈ T, ‖x - a‖ ^ 2 = s) (hb : ∀ x ∈ T, ‖x - b‖ ^ 2 = s') :
    ∀ v ∈ vectorSpan ℝ T, inner ℝ v (a - b) = 0 := by
  intro v hv
  rcases T.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · simp only [vectorSpan_empty, Submodule.mem_bot] at hv
    simp [hv]
  · rw [vectorSpan_eq_span_vsub_set_right ℝ hx0] at hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨x, hx, rfl⟩
      have h1 := ha x hx
      have h2 := ha x0 hx0
      have h3 := hb x hx
      have h4 := hb x0 hx0
      rw [norm_sub_sq_real] at h1 h2 h3 h4
      simp only [vsub_eq_sub, inner_sub_left, inner_sub_right]
      linarith
    · simp
    · intro u w _ _ hu hw
      rw [inner_add_left, hu, hw, add_zero]
    · intro c u _ hu
      rw [inner_smul_left, hu, mul_zero]

theorem Circ.eq_of_mem {T : Set E} {q q' : E} {s s' : ℝ} (h : Circ T q s) (h' : Circ T q' s') :
    q = q' := by
  have hv : q - q' ∈ vectorSpan ℝ T := by
    have := AffineSubspace.vsub_mem_direction h.1 h'.1
    rwa [direction_affineSpan] at this
  have := inner_vectorSpan_sub_eq_zero h.2 h'.2 (q - q') hv
  rw [inner_self_eq_zero] at this
  exact sub_eq_zero.mp this

theorem Circ.s_eq {T : Set E} {q q' : E} {s s' : ℝ} (h : Circ T q s) (h' : Circ T q' s')
    (hT : T.Nonempty) : s = s' := by
  obtain ⟨x, hx⟩ := hT
  rw [← h.2 x hx, ← h'.2 x hx, h.eq_of_mem h']

/-- Pythagoras: a point `a` at squared distance `sa` from all points of `T` has
`sa = s + |a - q|²`. -/
theorem Circ.pythag {T : Set E} {q : E} {s : ℝ} (h : Circ T q s) {a : E} {sa : ℝ}
    (ha : ∀ x ∈ T, ‖x - a‖ ^ 2 = sa) (hT : T.Nonempty) : sa = s + ‖a - q‖ ^ 2 := by
  obtain ⟨x, hx⟩ := hT
  have hxq : x - q ∈ vectorSpan ℝ T := by
    have := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ T hx) h.1
    rwa [direction_affineSpan] at this
  have h0 := inner_vectorSpan_sub_eq_zero ha h.2 (x - q) hxq
  have h1 := ha x hx
  have h2 := h.2 x hx
  have e : x - a = (x - q) - (a - q) := by abel
  rw [e, norm_sub_sq_real, h0, h2] at h1
  linarith

/-- The circumcenter of `T` (an arbitrary point if there is none). -/
noncomputable def cc (T : Set E) : E := Classical.epsilon fun q => ∃ s, Circ T q s

/-- The squared circumradius of `T` (an arbitrary number if there is no circumcenter). -/
noncomputable def cr2 (T : Set E) : ℝ := Classical.epsilon fun s => Circ T (cc T) s

theorem Circ.cc_eq {T : Set E} {q : E} {s : ℝ} (h : Circ T q s) : cc T = q :=
  (Classical.epsilon_spec (p := fun q => ∃ s, Circ T q s) ⟨q, s, h⟩).choose_spec.eq_of_mem h

theorem Circ.cr2_eq {T : Set E} {q : E} {s : ℝ} (h : Circ T q s) (hT : T.Nonempty) : cr2 T = s := by
  have h1 : Circ T (cc T) s := by rw [h.cc_eq]; exact h
  exact (Classical.epsilon_spec (p := fun s => Circ T (cc T) s) ⟨s, h1⟩).s_eq h1 hT

theorem Circ.spec {T : Set E} {q : E} {s : ℝ} (h : Circ T q s) (hT : T.Nonempty) :
    Circ T (cc T) (cr2 T) := by
  rw [h.cc_eq, h.cr2_eq hT]; exact h

theorem circ_singleton (p : E) : Circ {p} p 0 :=
  ⟨subset_affineSpan ℝ _ rfl, fun x hx => by rw [mem_singleton_iff.1 hx]; simp⟩

/-- `|y - p|² - |y - x|²` is the affine function `2⟨y, x - p⟩ + |p|² - |x|²` of `y`. -/
theorem bis_eq (y p x : E) :
    ‖y - p‖ ^ 2 - ‖y - x‖ ^ 2 = 2 * inner ℝ y (x - p) + ‖p‖ ^ 2 - ‖x‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]
  ring

omit [InnerProductSpace ℝ E] in
theorem mem_voronoiCell_iff_sq {X : Set E} {p y : E} :
    y ∈ voronoiCell X p ↔ ∀ x ∈ X, ‖y - p‖ ^ 2 ≤ ‖y - x‖ ^ 2 := by
  refine forall₂_congr fun x _ => ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).symm

theorem convex_voronoiCell (X : Set E) (p : E) : Convex ℝ (voronoiCell X p) := by
  intro y hy y' hy' a b ha hb hab
  rw [mem_voronoiCell_iff_sq] at hy hy' ⊢
  intro x hx
  have h1 := hy x hx
  have h2 := hy' x hx
  have e1 := bis_eq y p x
  have e2 := bis_eq y' p x
  have e3 := bis_eq (a • y + b • y') p x
  rw [inner_add_left, inner_smul_left, inner_smul_left] at e3
  simp only [conj_trivial] at e3
  have h3 : a * (2 * inner ℝ y (x - p) + ‖p‖ ^ 2 - ‖x‖ ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ha (by linarith)
  have h4 : b * (2 * inner ℝ y' (x - p) + ‖p‖ ^ 2 - ‖x‖ ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hb (by linarith)
  have h5 : ‖p‖ ^ 2 - ‖x‖ ^ 2 = a * (‖p‖ ^ 2 - ‖x‖ ^ 2) + b * (‖p‖ ^ 2 - ‖x‖ ^ 2) := by
    rw [← add_mul, hab, one_mul]
  nlinarith

end Circ

section Null

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A measurable set that meets every line of direction `b` in at most one point is a null set. -/
theorem measure_null_of_line_inter (μ : Measure E) [μ.IsAddHaarMeasure] {s : Set E}
    (hs : MeasurableSet s) (b : E) (h : ∀ x ∈ s, ∀ t : ℝ, x + t • b ∈ s → t = 0) : μ s = 0 := by
  have hR : ∀ n : ℕ, μ (s ∩ ball 0 n) = 0 := by
    intro n
    set A := s ∩ ball (0 : E) n with hA
    have hAm : MeasurableSet A := hs.inter measurableSet_ball
    let t : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
    let f : ℕ → Set E := fun m => (fun y => y + (-(t m • b))) ⁻¹' A
    have hfm : ∀ m, MeasurableSet (f m) := fun m => hAm.preimage (by fun_prop)
    have hfμ : ∀ m, μ (f m) = μ A := fun m => measure_preimage_add_right μ _ A
    have hdisj : Pairwise (Function.onFun Disjoint f) := by
      intro m m' hmm
      rw [Function.onFun, Set.disjoint_left]
      intro y hy hy'
      have h1 : y + (-(t m • b)) ∈ s := hy.1
      have h2 : y + (-(t m' • b)) ∈ s := hy'.1
      have e : y + (-(t m' • b)) = (y + (-(t m • b))) + (t m - t m') • b := by
        rw [sub_smul]; abel
      rw [e] at h2
      have h3 := h _ h1 _ h2
      have h4 : t m = t m' := by linarith
      apply hmm
      simp only [t] at h4
      have h5 : (m : ℝ) + 1 = (m' : ℝ) + 1 := by
        have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hm' : (0 : ℝ) < (m' : ℝ) + 1 := by positivity
        field_simp at h4
        linarith
      exact_mod_cast add_right_cancel h5
    have hsub : ⋃ m, f m ⊆ ball (0 : E) (n + ‖b‖) := by
      intro y hy
      obtain ⟨m, hm⟩ := mem_iUnion.1 hy
      have h1 : y + (-(t m • b)) ∈ ball (0 : E) n := hm.2
      rw [mem_ball_zero_iff] at h1 ⊢
      have ht : |t m| ≤ 1 := by
        simp only [t]
        rw [abs_of_nonneg (by positivity)]
        rw [div_le_one (by positivity)]
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
      calc ‖y‖ = ‖(y + (-(t m • b))) + t m • b‖ := by congr 1; abel
        _ ≤ ‖y + (-(t m • b))‖ + ‖t m • b‖ := norm_add_le _ _
        _ < n + ‖b‖ := by
            rw [norm_smul, Real.norm_eq_abs]
            have : |t m| * ‖b‖ ≤ 1 * ‖b‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg b)
            linarith
    by_contra hne
    have h1 : μ (⋃ m, f m) = ∑' m, μ (f m) := measure_iUnion hdisj hfm
    have h2 : (∑' m : ℕ, μ (f m)) = ⊤ := by
      simp only [hfμ]
      exact ENNReal.tsum_const_eq_top_of_ne_zero hne
    have h3 : μ (⋃ m, f m) < ⊤ := (measure_mono hsub).trans_lt measure_ball_lt_top
    rw [h1, h2] at h3
    exact lt_irrefl _ h3
  have hcov : s ⊆ ⋃ n : ℕ, s ∩ ball 0 n := by
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    exact mem_iUnion.2 ⟨n, hx, mem_ball_zero_iff.2 hn⟩
  exact measure_mono_null hcov (measure_iUnion_null hR)

end Null

end D4Packing.Voronoi
