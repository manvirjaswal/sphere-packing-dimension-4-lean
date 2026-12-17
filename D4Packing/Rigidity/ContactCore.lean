/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Rigidity.HexagonStresses

/-!
# The contact estimate in coordinates

The contact estimate (5.1) of Lemma 5.4 for a code already relabeled and rotated so that
`w_i = u_i + e_i`, with the identity as the labeling and the identity as the best rotation. The best
rotation enters only through its first-order condition: `Σ_i w_i u_iᵗ` is symmetric.
-/

open Matrix Finset

namespace D4Packing.Rigidity

/-- The contact estimate (5.1) after the relabeling and rotation of the proof of Lemma 5.4, squared:
`d²(1 − d²/4) ≤ 6(‖h‖ + √(15/14) d²)²`, where `d² = Σ_i |w_i − u_i|²` and `h_ij = (x_ij − 1/2)₊` on
the edges. The hypothesis `hrot` is the first-order condition of the best rotation. Sums over the
edges are taken over ordered adjacent pairs, and the two terms on the right enter through bounds
`A ≥ √6 ‖h‖` and `B ≥ √(45/7) d²`, given squared (`hAe`, `hBd`), so that the statement has no
square root. -/
theorem contact_estimate_core (w : Fin 24 → Fin 4 → ℝ) (hw : ∀ i, w i ⬝ᵥ w i = 1)
    (hrot : ∀ a b : Fin 4, ∑ i, (u i b * w i a - u i a * w i b) = 0)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAe : 3 * edgeSum (fun i j => (max (w i ⬝ᵥ w j - 1 / 2) 0) ^ 2) ≤ A ^ 2)
    (hBd : 45 / 7 * (∑ i, (w i - u i) ⬝ᵥ (w i - u i)) ^ 2 ≤ B ^ 2) :
    (∑ i, (w i - u i) ⬝ᵥ (w i - u i)) * (1 - (∑ i, (w i - u i) ⬝ᵥ (w i - u i)) / 4) ≤
      (A + B) ^ 2 := by
  set e : Fin 24 → Fin 4 → ℝ := fun i => w i - u i with he
  set α : Fin 24 → ℝ := fun i => e i ⬝ᵥ e i with hα
  set D2 : ℝ := ∑ i, α i with hD2
  have hα0 : ∀ i, 0 ≤ α i := fun i => dot_self_nonneg _
  have hBd' : 45 / 7 * D2 ^ 2 ≤ B ^ 2 := hBd
  -- ⟨u_i, e_i⟩ = -α_i/2
  have hue : ∀ i, u i ⬝ᵥ e i = - α i / 2 := by
    intro i
    have h1 : α i = w i ⬝ᵥ w i - u i ⬝ᵥ w i - (w i ⬝ᵥ u i - u i ⬝ᵥ u i) := by
      simp only [hα, he, sub_dotProduct, dotProduct_sub]
    have h2 : u i ⬝ᵥ e i = u i ⬝ᵥ w i - u i ⬝ᵥ u i := by simp only [he, dotProduct_sub]
    rw [h2, h1, hw i, u_unit, dotProduct_comm (w i) (u i)]
    ring
  -- e is orthogonal to the rotations, so ‖Me‖² ≥ d² − P/4
  have hrote : ∀ a b : Fin 4, ∑ i, (u i b * e i a - u i a * e i b) = 0 := by
    intro a b
    rw [← hrot a b]
    exact Finset.sum_congr rfl fun i _ => by simp only [he, Pi.sub_apply]; ring
  have hgap := gap e hrote
  have hP : ∑ i, (u i ⬝ᵥ e i) ^ 2 = (∑ i, α i ^ 2) / 4 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [hue i]; ring
  rw [hP] at hgap
  have hgap' : 2 * (D2 - (∑ i, α i ^ 2) / 4) ≤ edgeSum (fun i j => Mop e i j ^ 2) := hgap
  have hprod := edgeSum_prod_le α hα0
  have hPle : ∑ i, α i ^ 2 ≤ D2 ^ 2 := by
    have h0 : 0 ≤ edgeSum (fun i j => α i * α j) := by
      unfold edgeSum
      refine Finset.sum_nonneg fun e' _ => ?_
      split_ifs
      · exact mul_nonneg (hα0 _) (hα0 _)
      · exact le_refl _
    linarith
  -- the hexagon stresses: ‖Me‖ ≤ √6 ‖(Me)₊‖
  have hstress := stress_ineq e
  -- on an edge, (Me)_ij = x_ij − 1/2 + r_ij
  set p : Fin 24 → Fin 24 → ℝ := fun i j => max (w i ⬝ᵥ w j - 1 / 2) 0 with hp
  set r : Fin 24 → Fin 24 → ℝ := fun i j => (α i + α j) / 4 - e i ⬝ᵥ e j with hr
  have hMe : ∀ i j, adjZ i j → Mop e i j = (w i ⬝ᵥ w j - 1 / 2) + r i j := by
    intro i j h
    have c1 : w i ⬝ᵥ u i = u i ⬝ᵥ w i := dotProduct_comm _ _
    have c2 : w i ⬝ᵥ u j = u j ⬝ᵥ w i := dotProduct_comm _ _
    have c3 : w j ⬝ᵥ u i = u i ⬝ᵥ w j := dotProduct_comm _ _
    have c4 : w j ⬝ᵥ u j = u j ⬝ᵥ w j := dotProduct_comm _ _
    have c5 : u j ⬝ᵥ u i = u i ⬝ᵥ u j := dotProduct_comm _ _
    have hij := u_adj i j h
    simp only [Mop, hr, hα, he, sub_dotProduct, dotProduct_sub, smul_dotProduct, smul_eq_mul]
    linarith [hw i, hw j, u_unit i, u_unit j]
  have hpos : ∀ i j, adjZ i j → (max (Mop e i j) 0) ^ 2 ≤ (p i j + |r i j|) ^ 2 := by
    intro i j h
    rw [hMe i j h]
    have h1 : w i ⬝ᵥ w j - 1 / 2 ≤ p i j := le_max_left _ _
    have h2 : 0 ≤ p i j := le_max_right _ _
    have h3 : r i j ≤ |r i j| := le_abs_self _
    have h4 : 0 ≤ |r i j| := abs_nonneg _
    have h5 : max (w i ⬝ᵥ w j - 1 / 2 + r i j) 0 ≤ p i j + |r i j| :=
      max_le (by linarith) (by linarith)
    have h6 : 0 ≤ max (w i ⬝ᵥ w j - 1 / 2 + r i j) 0 := le_max_right _ _
    exact pow_le_pow_left₀ h6 h5 2
  -- ‖r‖ ≤ √(15/14) d², edge by edge
  have hSr : edgeSum (fun i j => |r i j| ^ 2) ≤ 15 / 7 * D2 ^ 2 := by
    have h1 : ∀ i j, adjZ i j →
        |r i j| ^ 2 ≤ (15 / 112) * (α i ^ 2 + α j ^ 2) + (15 / 7) * (α i * α j) := by
      intro i j _
      rw [sq_abs]
      have hcs : (e i ⬝ᵥ e j) ^ 2 ≤ α i * α j := dot_sq_le (e i) (e j)
      simp only [hr]
      nlinarith [sq_nonneg (8 * ((α i + α j) / 4) + 7 * (e i ⬝ᵥ e j)), hcs]
    have h2 : edgeSum (fun i j => (15 / 112) * (α i ^ 2 + α j ^ 2) + (15 / 7) * (α i * α j))
        = (15 / 112) * (8 * ∑ i, α i ^ 2 + 8 * ∑ i, α i ^ 2)
          + (15 / 7) * edgeSum (fun i j => α i * α j) := by
      rw [edgeSum_add (fun i j => (15 / 112) * (α i ^ 2 + α j ^ 2))
        (fun i j => (15 / 7) * (α i * α j)), edgeSum_mul, edgeSum_mul,
        edgeSum_add (fun i _ => α i ^ 2) (fun _ j => α j ^ 2), edgeSum_fst, edgeSum_snd]
    have h3 := edgeSum_le _ _ h1
    rw [h2] at h3
    linarith
  -- ‖(Me)₊‖ ≤ ‖(x − 1/2)₊‖ + ‖r‖, with the bounds A/√3 and B/√3 over ordered pairs
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hA' : edgeSum (fun i j => p i j ^ 2) ≤ (A / Real.sqrt 3) ^ 2 := by
    rw [div_pow, hs3sq]
    linarith
  have hB' : edgeSum (fun i j => |r i j| ^ 2) ≤ (B / Real.sqrt 3) ^ 2 := by
    rw [div_pow, hs3sq]
    linarith
  have hMk := edge_minkowski p (fun i j => |r i j|) (A / Real.sqrt 3) (B / Real.sqrt 3)
    (div_nonneg hA hs3.le) (div_nonneg hB hs3.le) hA' hB'
  have hDd : edgeSum (fun i j => (max (Mop e i j) 0) ^ 2) ≤ (A + B) ^ 2 / 3 := by
    have h := le_trans (edgeSum_le _ _ hpos) hMk
    rw [← add_div, div_pow, hs3sq] at h
    exact h
  have hgoal : D2 * (1 - D2 / 4) = D2 - D2 ^ 2 / 4 := by ring
  show D2 * (1 - D2 / 4) ≤ (A + B) ^ 2
  rw [hgoal]
  linarith

end D4Packing.Rigidity
