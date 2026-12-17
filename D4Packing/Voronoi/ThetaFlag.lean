/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Voronoi.ThetaGeo
import D4Packing.Voronoi.Theta
import D4Packing.Voronoi.Null

/-!
# The fraction `Θ` of one flag

Part of Lemma 2.3: for an order of five sites (`k = 4`), or of four sites with an apex point `a`
(`k = 3`), the fraction of the directions at `q₁` orthogonal to `x₁ − x₀` along which rays from
`q₁` enter the face `conv{q₁, q₂, q₃, q₄}` opposite `x₀` is `Θ = D/(8π) · 𝔼 t⁻³`. Lemma 2.2 enters
as the hypothesis `LemSites`.
-/

namespace D4Packing.Voronoi

open MeasureTheory Metric Set Real D4Packing.CellBounds D4Packing.PackingBounds

variable {X : Set E4} {k : ℕ} {x : Fin (k + 1) → E4}

section Hyp

variable (hsites : LemSites) (hX : PackingSet X) (hc : Chain X x) {a : E4}
    (ha : k < 4 → IsApexPt x a)
include hsites hX hc ha

theorem norm_edge_pos (hk : 3 ≤ k) {i : ℕ} (hi4 : i < 4) : 0 < ‖qI x a (i + 1) - qI x a i‖ := by
  have hk4 := hc.le_four hsites hX
  rw [norm_edge hsites hX hc ha hi4]
  apply Real.sqrt_pos.2
  rcases lt_or_eq_of_le (show i ≤ k by omega) with h | h
  · linarith [sI_strict hsites hX hc h]
  · have e : sI x (i + 1) = 2 := by unfold sI; rw [ite_eq_right (by omega)]
    linarith [sI_lt_two hsites hX hc (i := i) (by omega)]

/-- For `k ≥ 3` the normal `n₀ = x₁ − x₀` and the edges `q₂ − q₁, q₃ − q₂, q₄ − q₃` of the flag
form a `FaceData`. -/
theorem faceData_flag (hk : 3 ≤ k) :
    FaceData (x 1 - x 0) (qI x a 2 - qI x a 1) (qI x a 3 - qI x a 2) (qI x a 4 - qI x a 3) := by
  have hx : x 1 - x 0 = (2 : ℝ) • (qI x a 1 - qI x a 0) := by
    rw [qI_one x (by omega) a, qI_zero, midpoint_sub_left']
    module
  have o01 : inner ℝ (qI x a 1 - qI x a 0) (qI x a 2 - qI x a 1) = 0 :=
    inner_edge_edge hsites hX hc ha (i := 0) (j := 1) (by norm_num) (by norm_num)
  have o02 : inner ℝ (qI x a 1 - qI x a 0) (qI x a 3 - qI x a 2) = 0 :=
    inner_edge_edge hsites hX hc ha (i := 0) (j := 2) (by norm_num) (by norm_num)
  have o03 : inner ℝ (qI x a 1 - qI x a 0) (qI x a 4 - qI x a 3) = 0 :=
    inner_edge_edge hsites hX hc ha (i := 0) (j := 3) (by norm_num) (by norm_num)
  have e0 : qI x a 1 - qI x a 0 ≠ 0 := edge_ne_zero hsites hX hc ha (i := 0) (by omega)
  refine ⟨?_, inner_edge_edge hsites hX hc ha (i := 1) (j := 2) (by norm_num) (by norm_num),
    inner_edge_edge hsites hX hc ha (i := 1) (j := 3) (by norm_num) (by norm_num),
    inner_edge_edge hsites hX hc ha (i := 2) (j := 3) (by norm_num) (by norm_num), ?_, ?_, ?_,
    norm_edge_pos hsites hX hc ha hk (i := 1) (by norm_num),
    norm_edge_pos hsites hX hc ha hk (i := 2) (by norm_num),
    norm_edge_pos hsites hX hc ha hk (i := 3) (by norm_num)⟩
  · rw [hx]
    exact smul_ne_zero two_ne_zero e0
  · rw [hx, real_inner_smul_left, o01, mul_zero]
  · rw [hx, real_inner_smul_left, o02, mul_zero]
  · rw [hx, real_inner_smul_left, o03, mul_zero]

omit hsites hX hc ha in
theorem flagFace_eq_faceF (a : E4) :
    flagFace x a = faceF (qI x a 1) (qI x a 2 - qI x a 1) (qI x a 3 - qI x a 2)
      (qI x a 4 - qI x a 3) := by
  unfold flagFace faceF
  have h2 : qI x a 1 + (qI x a 2 - qI x a 1) = qI x a 2 := by abel
  have h3 : qI x a 2 + (qI x a 3 - qI x a 2) = qI x a 3 := by abel
  have h4 : qI x a 3 + (qI x a 4 - qI x a 3) = qI x a 4 := by abel
  rw [h2, h3, h4]
  congr 1
  simp only [Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union]

/-- Part of Lemma 2.3, for orders of four or five sites, from Lemma 2.2: the face of the flag
opposite `x₀` takes the fraction `Θ = D/(8π) 𝔼 t⁻³` of the directions at `q₁` orthogonal to
`x₁ − x₀`. -/
theorem dirFracPerp_flagFace (hk : 3 ≤ k) :
    dirFracPerp (x 1 - x 0) (qI x a 1) (flagFace x a) =
      Θform k (sI x 1) (sI x 2) (sI x 3) (sI x 4) := by
  have H := faceData_flag hsites hX hc ha hk
  have s12 : ‖qI x a 2 - qI x a 1‖ ^ 2 = sI x 2 - sI x 1 :=
    sq_norm_edge hsites hX hc ha (i := 1) (by norm_num)
  have s23 : ‖qI x a 3 - qI x a 2‖ ^ 2 = sI x 3 - sI x 2 :=
    sq_norm_edge hsites hX hc ha (i := 2) (by norm_num)
  have s34 : ‖qI x a 4 - qI x a 3‖ ^ 2 = sI x 4 - sI x 3 :=
    sq_norm_edge hsites hX hc ha (i := 3) (by norm_num)
  have n12 : ‖qI x a 2 - qI x a 1‖ = √(sI x 2 - sI x 1) :=
    norm_edge hsites hX hc ha (i := 1) (by norm_num)
  have n23 : ‖qI x a 3 - qI x a 2‖ = √(sI x 3 - sI x 2) :=
    norm_edge hsites hX hc ha (i := 2) (by norm_num)
  have n34 : ‖qI x a 4 - qI x a 3‖ = √(sI x 4 - sI x 3) :=
    norm_edge hsites hX hc ha (i := 3) (by norm_num)
  have hT : ∀ u v, Tq ‖qI x a 2 - qI x a 1‖ ‖qI x a 3 - qI x a 2‖ ‖qI x a 4 - qI x a 3‖ u v =
      (sI x 2 - sI x 1) + (sI x 3 - sI x 2) * u ^ 2 + (sI x 4 - sI x 3) * v ^ 2 := by
    intro u v
    unfold Tq
    rw [s12, s23, s34]
  rw [flagFace_eq_faceF, dirFracPerp_faceF H]
  simp only [hT]
  unfold Θform IΘ tt Dfun
  rw [ite_eq_right (by omega), ite_eq_right (by omega), n12, n23, n34]

end Hyp


end D4Packing.Voronoi
