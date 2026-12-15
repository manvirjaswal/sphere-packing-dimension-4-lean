/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Voronoi.Inner

/-!
# Hyperplanes of a flag, for the null sets of Proposition 2.9

In the proof of Proposition 2.9 the flags meet only in null sets: a point of a flag whose peeling
weights (`flag_peel`) are not all strictly between `0` and `1` lies on a hyperplane through all the
vertices of the flag but one. This file proves that the squared circumradii `s_i` increase strictly
along an order, that hyperplanes are convex null sets, and constructs the hyperplane through all the
vertices of a flag except `q_{i+1}` (`hypNormal`). Lemma 2.2 enters as the hypothesis `LemSites`.
-/

namespace D4Packing.Voronoi

open MeasureTheory Metric Set Real D4Packing.CellBounds D4Packing.PackingBounds

variable {X : Set E4} {k : ℕ} {x : Fin (k + 1) → E4}

/-- The squared circumradii increase strictly along an order, so that the edge lengths `f_i` of a
flag are positive (Section 2.3). -/
theorem sI_strict (hsites : LemSites) (hX : PackingSet X) (hc : Chain X x) {i : ℕ} (hi : i < k) :
    sI x i < sI x (i + 1) := by
  have G := hc.good hsites hX i
  have G' := hc.good hsites hX (i + 1)
  have hpy := G.circ.pythag (a := cc (pre x (i + 1))) (sa := cr2 (pre x (i + 1)))
    (fun y hy => G'.circ.2 y (pre_mono (Nat.le_succ i) hy)) ⟨x 0, zero_mem_pre i⟩
  have hz := G.far _ (hc.mem ⟨i + 1, by omega⟩) (not_mem_pre hc.inj hi)
  have hz' := G'.circ.2 (x ⟨i + 1, by omega⟩) ⟨⟨i + 1, by omega⟩, le_rfl, rfl⟩
  simp only [sI, show i ≤ k by omega, show i + 1 ≤ k by omega, ↓reduceIte]
  rcases (sq_nonneg ‖cc (pre x (i + 1)) - cc (pre x i)‖).eq_or_lt with h | h
  · exfalso
    have h1 : cc (pre x (i + 1)) = cc (pre x i) := by
      have : ‖cc (pre x (i + 1)) - cc (pre x i)‖ = 0 := pow_eq_zero_iff (by norm_num) |>.1 h.symm
      exact sub_eq_zero.1 (norm_eq_zero.1 this)
    rw [h1] at hz'
    rw [← h] at hpy
    linarith
  · linarith

theorem volume_hyperplane (c : E4) {n : E4} (hn : n ≠ 0) :
    volume {w : E4 | inner ℝ (w - c) n = 0} = 0 := by
  refine measure_null_of_line_inter volume ?_ n ?_
  · exact (isClosed_eq (by fun_prop) continuous_const).measurableSet
  · intro w hw t ht
    have hw' : inner ℝ (w - c) n = 0 := hw
    have ht' : inner ℝ (w + t • n - c) n = 0 := ht
    have e : w + t • n - c = (w - c) + t • n := by abel
    rw [e, inner_add_left, real_inner_smul_left, hw', zero_add, real_inner_self_eq_norm_sq] at ht'
    rcases mul_eq_zero.1 ht' with h | h
    · exact h
    · exact absurd (norm_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 h)) hn

theorem convex_hyperplane (c n : E4) : Convex ℝ {w : E4 | inner ℝ (w - c) n = 0} := by
  intro y hy y' hy' a b _ _ hab
  have hy1 : inner ℝ (y - c) n = 0 := hy
  have hy2 : inner ℝ (y' - c) n = 0 := hy'
  show inner ℝ (a • y + b • y' - c) n = 0
  have e : a • y + b • y' - c = a • (y - c) + b • (y' - c) + (a + b - 1) • c := by module
  rw [e, hab, sub_self, zero_smul, add_zero, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, hy1, hy2]
  ring

theorem hyp_after' {u p r : E4} (h1 : inner ℝ u p = 0) (h2 : inner ℝ u r = 0) :
    inner ℝ u (‖r‖ ^ 2 • p - ‖p‖ ^ 2 • r) = 0 := by
  rw [inner_sub_right, inner_smul_right, inner_smul_right, h1, h2]
  ring

theorem hyp_before' {u p r : E4} (h0 : inner ℝ p r = 0) (h1 : inner ℝ u p = 0)
    (h2 : inner ℝ u r = 0) : inner ℝ (u - p - r) (‖r‖ ^ 2 • p - ‖p‖ ^ 2 • r) = 0 := by
  have h0' : inner ℝ r p = 0 := by rw [real_inner_comm]; exact h0
  simp only [inner_sub_left, inner_sub_right, inner_smul_right, h0, h0', h1, h2,
    real_inner_self_eq_norm_sq]
  ring

theorem hyp_normal_ne' {p r : E4} (h0 : inner ℝ p r = 0) (hp : p ≠ 0) (hr : r ≠ 0) :
    ‖r‖ ^ 2 • p - ‖p‖ ^ 2 • r ≠ 0 := by
  intro h
  have h1 : inner ℝ p (‖r‖ ^ 2 • p - ‖p‖ ^ 2 • r) = 0 := by rw [h, inner_zero_right]
  rw [inner_sub_right, inner_smul_right, inner_smul_right, h0, real_inner_self_eq_norm_sq,
    mul_zero, sub_zero] at h1
  have := mul_pos (pow_pos (norm_pos_iff.2 hr) 2) (pow_pos (norm_pos_iff.2 hp) 2)
  linarith

section Hyp

variable (hsites : LemSites) (hX : PackingSet X) (hc : Chain X x) {a : E4}
    (ha : k < 4 → IsApexPt x a)
include hsites hX hc ha

/-- A vector of the span of `x₀, …, x_m` is orthogonal to `q_j - q_m` for `m ≤ j`. -/
theorem inner_span_later {m j : ℕ} (hmj : m ≤ j) (hj : j ≤ 4) {u : E4}
    (hu : u ∈ vectorSpan ℝ (pre x m)) : inner ℝ u (qI x a j - qI x a m) = 0 :=
  inner_vectorSpan_sub_eq_zero
    (fun y hy => sq_dist_qI hsites hX hc ha hj y (pre_mono hmj hy))
    (fun y hy => sq_dist_qI hsites hX hc ha (hmj.trans hj) y hy) u hu

omit ha in
theorem qI_sub_mem {l l' m : ℕ} (hl : l ≤ k) (hl' : l' ≤ k) (h : l ≤ m) (h' : l' ≤ m) :
    qI x a l - qI x a l' ∈ vectorSpan ℝ (pre x m) := by
  have h1 := qI_mem_affineSpan hsites hX hc (a := a) hl h
  have h2 := qI_mem_affineSpan hsites hX hc (a := a) hl' h'
  have := AffineSubspace.vsub_mem_direction h1 h2
  rwa [direction_affineSpan] at this

theorem edge_ne_zero {i : ℕ} (hi : i < k) : qI x a (i + 1) - qI x a i ≠ 0 := by
  intro h
  have h1 := sq_norm_edge hsites hX hc ha (i := i) (by have := hc.le_four hsites hX; omega)
  have h2 := sI_strict hsites hX hc hi
  rw [h, norm_zero] at h1
  norm_num at h1
  linarith

/-- The normal of the hyperplane through all the vertices of a flag except `q_{i+1}`. -/
noncomputable def hypNormal (x : Fin (k + 1) → E4) (a : E4) (i : ℕ) : E4 :=
  ‖qI x a (i + 2) - qI x a (i + 1)‖ ^ 2 • (qI x a (i + 1) - qI x a i)
    - ‖qI x a (i + 1) - qI x a i‖ ^ 2 • (qI x a (i + 2) - qI x a (i + 1))

theorem hypNormal_ne {i : ℕ} (hi : i + 2 ≤ k) : hypNormal x a i ≠ 0 :=
  hyp_normal_ne'
    (inner_edge_edge hsites hX hc ha (i := i) (j := i + 1) (by omega)
      (by have := hc.le_four hsites hX; omega))
    (edge_ne_zero hsites hX hc ha (by omega)) (edge_ne_zero hsites hX hc ha (i := i + 1) (by omega))

/-- Every vertex of the flag other than `q_{i+1}` lies in the hyperplane through `q_{i+2}` with
normal `hypNormal`. -/
theorem vertex_mem_hyp {i : ℕ} (hi : i + 2 ≤ k) {j : ℕ} (hj : j ≤ 4) (hne : j ≠ i + 1) :
    inner ℝ (qI x a j - qI x a (i + 2)) (hypNormal x a i) = 0 := by
  have hk4 := hc.le_four hsites hX
  rcases Nat.lt_or_ge j (i + 1) with hlt | hge
  · have hu : qI x a j - qI x a i ∈ vectorSpan ℝ (pre x i) :=
      qI_sub_mem hsites hX hc (by omega) (by omega) (by omega) le_rfl
    have h0 := inner_edge_edge hsites hX hc ha (i := i) (j := i + 1) (by omega) (by omega)
    have h1 := inner_span_later hsites hX hc ha (m := i) (j := i + 1) (by omega) (by omega) hu
    have h2' := inner_span_later hsites hX hc ha (m := i) (j := i + 2) (by omega) (by omega) hu
    have h2 : inner ℝ (qI x a j - qI x a i) (qI x a (i + 2) - qI x a (i + 1)) = 0 := by
      have e : qI x a (i + 2) - qI x a (i + 1)
          = (qI x a (i + 2) - qI x a i) - (qI x a (i + 1) - qI x a i) := by abel
      rw [e, inner_sub_right, h1, h2', sub_zero]
    have e : qI x a j - qI x a (i + 2) = (qI x a j - qI x a i) - (qI x a (i + 1) - qI x a i)
        - (qI x a (i + 2) - qI x a (i + 1)) := by abel
    rw [e]
    exact hyp_before' h0 h1 h2
  · have hj2 : i + 2 ≤ j := by omega
    have hu1 : qI x a (i + 1) - qI x a i ∈ vectorSpan ℝ (pre x (i + 2)) :=
      qI_sub_mem hsites hX hc (by omega) (by omega) (by omega) (by omega)
    have hu2 : qI x a (i + 2) - qI x a (i + 1) ∈ vectorSpan ℝ (pre x (i + 2)) :=
      qI_sub_mem hsites hX hc (by omega) (by omega) le_rfl (by omega)
    have h1 := inner_span_later hsites hX hc ha (m := i + 2) (j := j) hj2 hj hu1
    have h2 := inner_span_later hsites hX hc ha (m := i + 2) (j := j) hj2 hj hu2
    rw [real_inner_comm] at h1 h2
    exact hyp_after' h1 h2

end Hyp

end D4Packing.Voronoi
