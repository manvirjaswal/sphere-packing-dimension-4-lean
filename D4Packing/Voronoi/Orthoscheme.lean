/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Voronoi.Simplex

/-!
# The volume of an orthoscheme

The volume of a simplex of `ℝ⁴` given by a path of five points, and of an orthoscheme, a simplex
whose successive edges are pairwise orthogonal: the product of the lengths of the edges divided by
`24`. This gives the volume `Ξ = D h/24` of a flag in Lemma 2.3.
-/

namespace D4Packing.Voronoi

open MeasureTheory Set Function
open scoped ENNReal

theorem convex_orderSimplex (n : ℕ) : Convex ℝ (orderSimplex n) := by
  refine Convex.inter ?_ (convex_Icc 0 1)
  intro x hx y hy a b ha hb _
  intro i j hij
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hx hij) ha) (mul_le_mul_of_nonneg_left (hy hij) hb)

/-- The simplex with vertices `p₀, …, p₄` is the set of the points
`p₄ + s₀(p₀ - p₁) + s₁(p₁ - p₂) + s₂(p₂ - p₃) + s₃(p₃ - p₄)` with `0 ≤ s₀ ≤ s₁ ≤ s₂ ≤ s₃ ≤ 1`. -/
theorem convexHull_path {V : Type*} [AddCommGroup V] [Module ℝ V] (p0 p1 p2 p3 p4 : V) :
    convexHull ℝ {p0, p1, p2, p3, p4} =
      (fun s : Fin 4 → ℝ =>
          p4 + (s 0 • (p0 - p1) + s 1 • (p1 - p2) + s 2 • (p2 - p3) + s 3 • (p3 - p4)))
        '' orderSimplex 4 := by
  apply Subset.antisymm
  · refine convexHull_min ?_ ?_
    · have hm : ∀ s : Fin 4 → ℝ, s 0 ≤ s 1 → s 1 ≤ s 2 → s 2 ≤ s 3 → Monotone s := by
        intro s h01 h12 h23
        refine Fin.monotone_iff_le_succ.2 fun i => ?_
        fin_cases i <;> simpa using by assumption
      have hI : ∀ s : Fin 4 → ℝ, 0 ≤ s 0 → s 3 ≤ 1 → Monotone s → s ∈ Icc (0 : Fin 4 → ℝ) 1 := by
        intro s h0 h3 hs
        refine ⟨fun i => ?_, fun i => ?_⟩
        · exact h0.trans (hs (Fin.zero_le i))
        · exact (hs (Fin.le_last i)).trans h3
      rintro x hx
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · refine ⟨![1, 1, 1, 1], ⟨hm _ (by simp) (by simp) (by simp), hI _ (by simp) (by simp)
          (hm _ (by simp) (by simp) (by simp))⟩, ?_⟩
        simp
      · refine ⟨![0, 1, 1, 1], ⟨hm _ (by simp) (by simp) (by simp), hI _ (by simp) (by simp)
          (hm _ (by simp) (by simp) (by simp))⟩, ?_⟩
        simp
      · refine ⟨![0, 0, 1, 1], ⟨hm _ (by simp) (by simp) (by simp), hI _ (by simp) (by simp)
          (hm _ (by simp) (by simp) (by simp))⟩, ?_⟩
        simp
      · refine ⟨![0, 0, 0, 1], ⟨hm _ (by simp) (by simp) (by simp), hI _ (by simp) (by simp)
          (hm _ (by simp) (by simp) (by simp))⟩, ?_⟩
        simp
      · refine ⟨![0, 0, 0, 0], ⟨hm _ (by simp) (by simp) (by simp), hI _ (by simp) (by simp)
          (hm _ (by simp) (by simp) (by simp))⟩, ?_⟩
        simp
    · rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩ a b ha hb hab
      refine ⟨a • s + b • s', convex_orderSimplex 4 hs hs' ha hb hab, ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (norm := module) (-1 : ℝ) • hab • p4
  · rintro _ ⟨s, ⟨hmono, h0, h1⟩, rfl⟩
    have h01 : s 0 ≤ s 1 := hmono (by decide)
    have h12 : s 1 ≤ s 2 := hmono (by decide)
    have h23 : s 2 ≤ s 3 := hmono (by decide)
    have hs0 : 0 ≤ s 0 := h0 0
    have hs3 : s 3 ≤ 1 := h1 3
    have key := (convex_convexHull ℝ ({p0, p1, p2, p3, p4} : Set V)).sum_mem
      (t := Finset.univ) (w := ![s 0, s 1 - s 0, s 2 - s 1, s 3 - s 2, 1 - s 3])
      (z := ![p0, p1, p2, p3, p4])
      (by intro i _; fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_five])
      (by intro i _; apply subset_convexHull; fin_cases i <;> simp)
    simp only [Fin.sum_univ_five] at key
    convert key using 1
    simp
    module

/-- The linear map of `ℝ⁴` that sends the `i`-th basis vector to `w i`. -/
noncomputable def edgeMap (w : Fin 4 → EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.constr ℝ w

theorem edgeMap_apply (w : Fin 4 → EuclideanSpace ℝ (Fin 4)) (y : EuclideanSpace ℝ (Fin 4)) :
    edgeMap w y = y 0 • w 0 + y 1 • w 1 + y 2 • w 2 + y 3 • w 3 := by
  simp [edgeMap, Module.Basis.constr_apply_fintype, Fin.sum_univ_four]

/-- The volume of a simplex of `ℝ⁴` is `|det|/24`, the determinant being that of the linear map
that sends the basis vectors to the successive edges. -/
theorem volume_simplex (p0 p1 p2 p3 p4 : EuclideanSpace ℝ (Fin 4)) :
    volume (convexHull ℝ {p0, p1, p2, p3, p4}) =
      ENNReal.ofReal |LinearMap.det (edgeMap ![p0 - p1, p1 - p2, p2 - p3,
          p3 - p4])| * (24 : ℝ≥0∞)⁻¹ := by
  set TE : Set (EuclideanSpace ℝ (Fin 4)) := (WithLp.ofLp) ⁻¹' orderSimplex 4 with hTE
  have hvolTE : volume TE = (24 : ℝ≥0∞)⁻¹ := by
    rw [hTE, (PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage
      (isClosed_orderSimplex 4).measurableSet.nullMeasurableSet, volume_orderSimplex]
    norm_num [Nat.factorial]
  have himg : convexHull ℝ {p0, p1, p2, p3, p4} =
      (fun z => p4 + z) '' (edgeMap ![p0 - p1, p1 - p2, p2 - p3, p3 - p4] '' TE) := by
    rw [convexHull_path, Set.image_image]
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨WithLp.toLp 2 s, by simpa [hTE] using hs, ?_⟩
      simp [edgeMap_apply]
    · rintro ⟨y, hy, rfl⟩
      refine ⟨WithLp.ofLp y, hy, ?_⟩
      simp [edgeMap_apply]
  rw [himg, Set.image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap, hvolTE]

/-- The determinant of a linear map with pairwise orthogonal columns `w i` is, up to sign, the
product of their norms. -/
theorem abs_det_edgeMap_of_orthogonal (w : Fin 4 → EuclideanSpace ℝ (Fin 4))
    (h : ∀ i j, i ≠ j → inner ℝ (w i) (w j) = 0) :
    |LinearMap.det (edgeMap w)| = ∏ i, ‖w i‖ := by
  set b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis with hb
  set M := LinearMap.toMatrix b b (edgeMap w) with hM
  have hMij : ∀ i j, M i j = w j i := by
    intro i j
    simp [hM, hb, LinearMap.toMatrix_apply, edgeMap]
  have hgram : M.transpose * M = Matrix.diagonal fun j => ‖w j‖ ^ 2 := by
    ext j k
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, hMij]
    have hin : inner ℝ (w j) (w k) = ∑ i, w j i * w k i := by
      simp [PiLp.inner_apply, mul_comm]
    rw [← hin]
    by_cases hjk : j = k
    · subst hjk
      simp [real_inner_self_eq_norm_sq]
    · simp [Matrix.diagonal_apply_ne _ hjk, h j k hjk]
  have hdet : M.det ^ 2 = (∏ i, ‖w i‖) ^ 2 := by
    have := congrArg Matrix.det hgram
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at this
    rw [sq, this, Finset.prod_pow]
  rw [← LinearMap.det_toMatrix b, ← hM]
  rw [sq_eq_sq_iff_abs_eq_abs] at hdet
  rw [hdet, abs_of_nonneg (Finset.prod_nonneg fun i _ => norm_nonneg _)]

/-- The volume of an orthoscheme of `ℝ⁴`: a simplex `conv{p₀, …, p₄}` whose successive edges
`p₁ - p₀, p₂ - p₁, p₃ - p₂, p₄ - p₃` are pairwise orthogonal has volume the product of their lengths
divided by `24`. -/
theorem volume_orthoscheme (p0 p1 p2 p3 p4 : EuclideanSpace ℝ (Fin 4))
    (h12 : inner ℝ (p1 - p0) (p2 - p1) = 0) (h13 : inner ℝ (p1 - p0) (p3 - p2) = 0)
    (h14 : inner ℝ (p1 - p0) (p4 - p3) = 0) (h23 : inner ℝ (p2 - p1) (p3 - p2) = 0)
    (h24 : inner ℝ (p2 - p1) (p4 - p3) = 0) (h34 : inner ℝ (p3 - p2) (p4 - p3) = 0) :
    volume (convexHull ℝ {p0, p1, p2, p3, p4}) =
      ENNReal.ofReal (‖p1 - p0‖ * ‖p2 - p1‖ * ‖p3 - p2‖ * ‖p4 - p3‖ / 24) := by
  have rev : ∀ a b c d : EuclideanSpace ℝ (Fin 4), inner ℝ (a - b) (c - d) = inner ℝ (b - a) (d -
      c) := by
    intro a b c d
    rw [← neg_sub b a, ← neg_sub d c, inner_neg_neg]
  have g12 : inner ℝ (p0 - p1) (p1 - p2) = 0 := by rw [rev]; exact h12
  have g13 : inner ℝ (p0 - p1) (p2 - p3) = 0 := by rw [rev]; exact h13
  have g14 : inner ℝ (p0 - p1) (p3 - p4) = 0 := by rw [rev]; exact h14
  have g23 : inner ℝ (p1 - p2) (p2 - p3) = 0 := by rw [rev]; exact h23
  have g24 : inner ℝ (p1 - p2) (p3 - p4) = 0 := by rw [rev]; exact h24
  have g34 : inner ℝ (p2 - p3) (p3 - p4) = 0 := by rw [rev]; exact h34
  have g21 : inner ℝ (p1 - p2) (p0 - p1) = 0 := by rw [real_inner_comm]; exact g12
  have g31 : inner ℝ (p2 - p3) (p0 - p1) = 0 := by rw [real_inner_comm]; exact g13
  have g41 : inner ℝ (p3 - p4) (p0 - p1) = 0 := by rw [real_inner_comm]; exact g14
  have g32 : inner ℝ (p2 - p3) (p1 - p2) = 0 := by rw [real_inner_comm]; exact g23
  have g42 : inner ℝ (p3 - p4) (p1 - p2) = 0 := by rw [real_inner_comm]; exact g24
  have g43 : inner ℝ (p3 - p4) (p2 - p3) = 0 := by rw [real_inner_comm]; exact g34
  have horth : ∀ i j : Fin 4, i ≠ j →
      inner ℝ (![p0 - p1, p1 - p2, p2 - p3, p3 - p4] i) (![p0 - p1, p1 - p2, p2 - p3,
          p3 - p4] j) = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp; assumption)
  rw [volume_simplex, abs_det_edgeMap_of_orthogonal _ horth, Fin.prod_univ_four]
  have e : (24 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (24⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  rw [e, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp [div_eq_mul_inv, norm_sub_rev p0 p1, norm_sub_rev p1 p2, norm_sub_rev p2 p3,
      norm_sub_rev p3 p4]

end D4Packing.Voronoi
