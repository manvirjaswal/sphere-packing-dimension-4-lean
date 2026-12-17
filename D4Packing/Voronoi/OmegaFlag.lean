/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Voronoi.OmegaGeo
import D4Packing.Voronoi.ThetaFlag

/-!
# Lemma 2.3 for one flag: the fraction `Ω`, and the case of five sites

For an order of five sites (`k = 4`), or of four sites with an apex point `a` (`k = 3`), the
fraction of the directions at `x₀` along which rays from `x₀` enter the flag
`conv{x₀, q₁, q₂, q₃, q₄}` is `Ω = D h/(4π²) 𝔼 ∫₀¹ λ² dλ/(h² + λ²t²)²`. With the volume
`Ξ = D h/24` (`volume_real_flag`) and the fraction `Θ` (`dirFracPerp_flagFace`) this gives the
clause `k = 4` of Lemma 2.3 (`StatedOnly.LemFlag`). Lemma 2.2 enters as the hypothesis `LemSites`.
-/

namespace D4Packing.Voronoi

open MeasureTheory Metric Set Real D4Packing.CellBounds D4Packing.PackingBounds

variable {X : Set E4} {k : ℕ} {x : Fin (k + 1) → E4}

section Hyp

variable (hsites : LemSites) (hX : PackingSet X) (hc : Chain X x) {a : E4}
    (ha : k < 4 → IsApexPt x a)
include hsites hX hc ha

/-- The four edges `q_i − q_{i−1}` of a flag are pairwise orthogonal and nonzero. -/
theorem flagData_flag (hk : 3 ≤ k) :
    FlagData (qI x a 1 - qI x a 0) (qI x a 2 - qI x a 1) (qI x a 3 - qI x a 2)
      (qI x a 4 - qI x a 3) :=
  ⟨inner_edge_edge hsites hX hc ha (i := 0) (j := 1) (by norm_num) (by norm_num),
    inner_edge_edge hsites hX hc ha (i := 0) (j := 2) (by norm_num) (by norm_num),
    inner_edge_edge hsites hX hc ha (i := 0) (j := 3) (by norm_num) (by norm_num),
    inner_edge_edge hsites hX hc ha (i := 1) (j := 2) (by norm_num) (by norm_num),
    inner_edge_edge hsites hX hc ha (i := 1) (j := 3) (by norm_num) (by norm_num),
    inner_edge_edge hsites hX hc ha (i := 2) (j := 3) (by norm_num) (by norm_num),
    norm_edge_pos hsites hX hc ha hk (i := 0) (by norm_num),
    norm_edge_pos hsites hX hc ha hk (i := 1) (by norm_num),
    norm_edge_pos hsites hX hc ha hk (i := 2) (by norm_num),
    norm_edge_pos hsites hX hc ha hk (i := 3) (by norm_num)⟩

omit hsites hX hc ha in
/-- The flag written from `q₀ = x₀` and the edges. -/
theorem flag_eq_flagS (a : E4) :
    flag x a = flagS (qI x a 0) (qI x a 1 - qI x a 0) (qI x a 2 - qI x a 1) (qI x a 3 - qI x a 2)
      (qI x a 4 - qI x a 3) := by
  unfold flag flagS
  have h1 : qI x a 0 + (qI x a 1 - qI x a 0) = qI x a 1 := by abel
  have h2 : qI x a 1 + (qI x a 2 - qI x a 1) = qI x a 2 := by abel
  have h3 : qI x a 2 + (qI x a 3 - qI x a 2) = qI x a 3 := by abel
  have h4 : qI x a 3 + (qI x a 4 - qI x a 3) = qI x a 4 := by abel
  rw [h1, h2, h3, h4, qI_zero]
  congr 1
  simp only [Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union]

/-- Part of **Lemma 2.3**, from Lemma 2.2: the fraction `Ω` of one flag of an order of five sites,
or of four sites with an apex point, is `Ωform`. -/
theorem dirFrac_flag (hk : 3 ≤ k) :
    dirFrac (x 0) (flag x a) = Ωform k (sI x 1) (sI x 2) (sI x 3) (sI x 4) := by
  have H := flagData_flag hsites hX hc ha hk
  have s01 : ‖qI x a 1 - qI x a 0‖ ^ 2 = sI x 1 - sI x 0 :=
    sq_norm_edge hsites hX hc ha (i := 0) (by norm_num)
  have s12 : ‖qI x a 2 - qI x a 1‖ ^ 2 = sI x 2 - sI x 1 :=
    sq_norm_edge hsites hX hc ha (i := 1) (by norm_num)
  have s23 : ‖qI x a 3 - qI x a 2‖ ^ 2 = sI x 3 - sI x 2 :=
    sq_norm_edge hsites hX hc ha (i := 2) (by norm_num)
  have s34 : ‖qI x a 4 - qI x a 3‖ ^ 2 = sI x 4 - sI x 3 :=
    sq_norm_edge hsites hX hc ha (i := 3) (by norm_num)
  have n01 : ‖qI x a 1 - qI x a 0‖ = √(sI x 1 - sI x 0) :=
    norm_edge hsites hX hc ha (i := 0) (by norm_num)
  have n12 : ‖qI x a 2 - qI x a 1‖ = √(sI x 2 - sI x 1) :=
    norm_edge hsites hX hc ha (i := 1) (by norm_num)
  have n23 : ‖qI x a 3 - qI x a 2‖ = √(sI x 3 - sI x 2) :=
    norm_edge hsites hX hc ha (i := 2) (by norm_num)
  have n34 : ‖qI x a 4 - qI x a 3‖ = √(sI x 4 - sI x 3) :=
    norm_edge hsites hX hc ha (i := 3) (by norm_num)
  rw [sI_zero, sub_zero] at s01 n01
  have hs1 : 0 ≤ sI x 1 := by rw [← s01]; positivity
  have hT : ∀ u v, Tq ‖qI x a 2 - qI x a 1‖ ‖qI x a 3 - qI x a 2‖ ‖qI x a 4 - qI x a 3‖ u v =
      (sI x 2 - sI x 1) + (sI x 3 - sI x 2) * u ^ 2 + (sI x 4 - sI x 3) * v ^ 2 := by
    intro u v
    unfold Tq
    rw [s12, s23, s34]
  have hK : ∀ l u v, Kq ‖qI x a 1 - qI x a 0‖ ‖qI x a 2 - qI x a 1‖ ‖qI x a 3 - qI x a 2‖
      ‖qI x a 4 - qI x a 3‖ l u v = √(sI x 1) ^ 2 + l ^ 2 * tt (sI x 1) (sI x 2) (sI x 3) (sI x
          4) u v ^ 2 := by
    intro l u v
    have h0 : 0 ≤ (sI x 2 - sI x 1) + (sI x 3 - sI x 2) * u ^ 2 + (sI x 4 - sI x 3) * v ^ 2 := by
      rw [← hT]
      unfold Tq
      positivity
    unfold Kq tt
    rw [hT, s01, Real.sq_sqrt hs1, Real.sq_sqrt h0]
  rw [← qI_zero (x := x) a, flag_eq_flagS, dirFrac_flagS H]
  simp only [hK]
  unfold Ωform IΩ Dfun
  rw [ite_eq_right (by omega), ite_eq_right (by omega), n01, n12, n23, n34]
  ring

end Hyp

/-- **Lemma 2.3** for orders of five sites, from Lemma 2.2: the first conjunct of
`StatedOnly.LemFlag` (`Ξ`, `Ω` and `Θ` of the flag). -/
theorem lem_flag_five (hsites : LemSites) {X : Set E4} {k : ℕ} {x : Fin (k + 1) → E4}
    (hsm : SmallSet X x) (hk : k = 4) :
    volume.real (flag x 0) = Vform k (sI x 1) (sI x 2) (sI x 3) (sI x 4) ∧
      dirFrac (x 0) (flag x 0) = Ωform k (sI x 1) (sI x 2) (sI x 3) (sI x 4) ∧
      dirFracPerp (x 1 - x 0) (qI x 0 1) (flagFace x 0) =
        Θform k (sI x 1) (sI x 2) (sI x 3) (sI x 4) := by
  have hc := chain_of_smallSet hsm
  have ha : k < 4 → IsApexPt x 0 := fun h => absurd h (by omega)
  exact ⟨volume_real_flag hsites hsm.packing hc ha (by omega),
    dirFrac_flag hsites hsm.packing hc ha (by omega),
    dirFracPerp_flagFace hsites hsm.packing hc ha (by omega)⟩

end D4Packing.Voronoi
