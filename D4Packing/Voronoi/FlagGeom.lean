/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Voronoi.Small
import D4Packing.Voronoi.Orthoscheme

/-!
# The flag is an orthoscheme

As in Section 2.3, the successive edges `x₀q₁, q₁q₂, q₂q₃, q₃q₄` of the flag of an order are
pairwise orthogonal, with `|q_{i+1} − q_i|² = s_{i+1} − s_i`. Hence the volume `Ξ = D h / 24` of
Lemma 2.3 for orders of five sites (`k = 4`) and for orders of four sites with one apex (`k = 3`).
Lemma 2.2 enters as the hypothesis `LemSites`.
-/

namespace D4Packing.Voronoi

open MeasureTheory Metric Set Real D4Packing.CellBounds D4Packing.PackingBounds

variable {X : Set E4} {k : ℕ} {x : Fin (k + 1) → E4}

/-- An apex point of an order: a point at squared distance `2` from each of its sites. -/
def IsApexPt (x : Fin (k + 1) → E4) (a : E4) : Prop := ∀ i, ‖x i - a‖ ^ 2 = 2

theorem pre_self : pre x k = range x := pre_of_le le_rfl

theorem qI_zero (a : E4) : qI x a 0 = x 0 := by
  simp only [qI, Nat.zero_le, ↓reduceIte, pre_zero, cc_singleton]

theorem sI_zero : sI x 0 = 0 := by
  simp only [sI, Nat.zero_le, ↓reduceIte, pre_zero, cr2_singleton]

/-- The apex in an apex direction is an apex point. -/
theorem isApexPt_apex (hsites : LemSites) (hX : PackingSet X) (hc : Chain X x) {e : E4}
    (he : IsApexDir x e) : IsApexPt x (apex x e) := by
  intro j
  have G := hc.good hsites hX k
  rw [pre_self] at G
  have hq : qI x 0 k = cc (range x) := by simp only [qI, le_refl, ↓reduceIte, pre_self]
  have hs : sI x k = cr2 (range x) := by simp only [sI, le_refl, ↓reduceIte, pre_self]
  have hmem : x j - cc (range x) ∈ (affineSpan ℝ (range x)).direction :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (mem_range_self j)) G.circ.1
  have h0 : inner ℝ (x j - cc (range x)) e = 0 := by
    rw [real_inner_comm]; exact he.2 _ hmem
  have h1 := G.circ.2 (x j) (mem_range_self j)
  have h2 : (0 : ℝ) ≤ 2 - cr2 (range x) := by linarith [G.lt2]
  have h3 : ‖√(2 - cr2 (range x)) • e‖ ^ 2 = 2 - cr2 (range x) := by
    rw [norm_smul, he.1, mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h2]
  have e1 : x j - (cc (range x) + √(2 - cr2 (range x)) • e)
      = (x j - cc (range x)) - √(2 - cr2 (range x)) • e := by abel
  unfold apex
  rw [hq, hs, e1, norm_sub_sq_real, inner_smul_right, h0, h1, h3]
  ring

section Edges

variable (hsites : LemSites) (hX : PackingSet X) (hc : Chain X x) {a : E4}
    (ha : k < 4 → IsApexPt x a)
include hsites hX hc ha

/-- All sites `x₀, …, x_i` are at squared distance `s_i` from `q_i`. -/
theorem sq_dist_qI {i : ℕ} (hi : i ≤ 4) : ∀ y ∈ pre x i, ‖y - qI x a i‖ ^ 2 = sI x i := by
  intro y hy
  by_cases h : i ≤ k
  · simp only [qI, sI, h, ↓reduceIte]
    exact (hc.good hsites hX i).circ.2 y hy
  · simp only [qI, sI, h, ↓reduceIte]
    obtain ⟨j, -, rfl⟩ := hy
    exact ha (by omega) j

omit ha in
theorem qI_mem_affineSpan {i j : ℕ} (h : i ≤ k) (hij : i ≤ j) :
    qI x a i ∈ affineSpan ℝ (pre x j) := by
  have h1 := (hc.good hsites hX i).circ.1
  simp only [qI, h, ↓reduceIte]
  exact affineSpan_mono ℝ (pre_mono hij) h1

/-- The edge `q_i q_{i+1}` of a flag has squared length `s_{i+1} − s_i` (Section 2.3). -/
theorem sq_norm_edge {i : ℕ} (hi : i < 4) :
    ‖qI x a (i + 1) - qI x a i‖ ^ 2 = sI x (i + 1) - sI x i := by
  by_cases h : i ≤ k
  · have hC : Circ (pre x i) (qI x a i) (sI x i) := by
      simp only [qI, sI, h, ↓reduceIte]
      exact (hc.good hsites hX i).circ
    have := hC.pythag (a := qI x a (i + 1)) (sa := sI x (i + 1))
      (fun y hy => sq_dist_qI hsites hX hc ha (by omega) y (pre_mono (Nat.le_succ i) hy))
      ⟨x 0, zero_mem_pre i⟩
    linarith
  · have h' : ¬ i + 1 ≤ k := by omega
    simp only [qI, sI, h, h', ↓reduceIte, sub_self, norm_zero]
    norm_num

theorem norm_edge {i : ℕ} (hi : i < 4) :
    ‖qI x a (i + 1) - qI x a i‖ = √(sI x (i + 1) - sI x i) := by
  rw [← sq_norm_edge hsites hX hc ha hi, Real.sqrt_sq (norm_nonneg _)]

/-- The edges `q_i q_{i+1}` and `q_j q_{j+1}` of a flag are orthogonal for `i < j`. -/
theorem inner_edge_edge {i j : ℕ} (hij : i < j) (hj : j < 4) :
    inner ℝ (qI x a (i + 1) - qI x a i) (qI x a (j + 1) - qI x a j) = 0 := by
  by_cases h : j ≤ k
  · have hv : qI x a (i + 1) - qI x a i ∈ vectorSpan ℝ (pre x j) := by
      have h1 := qI_mem_affineSpan hsites hX hc (a := a) (i := i + 1) (j := j) (by omega) (by omega)
      have h2 := qI_mem_affineSpan hsites hX hc (a := a) (i := i) (j := j) (by omega) (by omega)
      have := AffineSubspace.vsub_mem_direction h1 h2
      rwa [direction_affineSpan] at this
    exact inner_vectorSpan_sub_eq_zero
      (fun y hy => sq_dist_qI hsites hX hc ha (by omega) y (pre_mono (Nat.le_succ j) hy))
      (fun y hy => sq_dist_qI hsites hX hc ha (by omega) y hy) _ hv
  · have h' : ¬ j + 1 ≤ k := by omega
    simp only [qI, h, h', ↓reduceIte, sub_self, inner_zero_right]

/-- The volume of a flag: the product of the lengths of its four edges, divided by `24`. -/
theorem volume_flag :
    volume (flag x a) = ENNReal.ofReal
      (√(sI x 1) * √(sI x 2 - sI x 1) * √(sI x 3 - sI x 2) * √(sI x 4 - sI x 3) / 24) := by
  have n01 : ‖qI x a 1 - qI x a 0‖ = √(sI x 1 - sI x 0) := norm_edge hsites hX hc ha (i :=
      0) (by norm_num)
  have n12 : ‖qI x a 2 - qI x a 1‖ = √(sI x 2 - sI x 1) := norm_edge hsites hX hc ha (i :=
      1) (by norm_num)
  have n23 : ‖qI x a 3 - qI x a 2‖ = √(sI x 3 - sI x 2) := norm_edge hsites hX hc ha (i :=
      2) (by norm_num)
  have n34 : ‖qI x a 4 - qI x a 3‖ = √(sI x 4 - sI x 3) := norm_edge hsites hX hc ha (i :=
      3) (by norm_num)
  have e := volume_orthoscheme (qI x a 0) (qI x a 1) (qI x a 2) (qI x a 3) (qI x a 4)
    (inner_edge_edge hsites hX hc ha (i := 0) (j := 1) (by norm_num) (by norm_num))
    (inner_edge_edge hsites hX hc ha (i := 0) (j := 2) (by norm_num) (by norm_num))
    (inner_edge_edge hsites hX hc ha (i := 0) (j := 3) (by norm_num) (by norm_num))
    (inner_edge_edge hsites hX hc ha (i := 1) (j := 2) (by norm_num) (by norm_num))
    (inner_edge_edge hsites hX hc ha (i := 1) (j := 3) (by norm_num) (by norm_num))
    (inner_edge_edge hsites hX hc ha (i := 2) (j := 3) (by norm_num) (by norm_num))
  rw [n01, n12, n23, n34, sI_zero, sub_zero, qI_zero] at e
  exact e

/-- Part of Lemma 2.3, for orders of four or five sites: the flag has volume `Ξ = D h / 24`. -/
theorem volume_real_flag (hk : 3 ≤ k) :
    volume.real (flag x a) = Vform k (sI x 1) (sI x 2) (sI x 3) (sI x 4) := by
  rw [measureReal_def, volume_flag hsites hX hc ha, ENNReal.toReal_ofReal (by positivity)]
  unfold Vform Dfun
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  ring

end Edges

end D4Packing.Voronoi
