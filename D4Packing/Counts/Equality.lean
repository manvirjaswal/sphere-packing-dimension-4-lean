/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Counts.Count

/-!
# The equality case of Theorem 1.4

A set with `Σ K₁ ≥ 24` has exactly `24` points of norm `2`, and every other point has norm at least
`ζ`; conversely, such a set has `Σ K₁ = 24`. The hypotheses are those of `thm_count`.
-/

namespace D4Packing.PackingBounds

open Finset

/-- For a set with mutual distances at least `2`, the sum of `K₁` is a finite sum over its points of
norm below `ζ`. -/
theorem count_support_sum {Y : Set E4}
    (hsep : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → 2 ≤ dist x y) :
    ∃ T : Finset E4, (∀ y, y ∈ T ↔ y ∈ Y ∧ ‖y‖ < ζ) ∧
      ∑' y : Y, K1 ‖(y : E4)‖ = ∑ y ∈ T, K1 ‖y‖ := by
  have hf : {y ∈ Y | ‖y‖ < ζ}.Finite := by
    apply (sep_inter_ball_finite hsep ζ).subset
    intro y hy
    exact ⟨hy.1, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hy.2.le)⟩
  let T := hf.toFinset
  have hT : ∀ y, y ∈ T ↔ y ∈ Y ∧ ‖y‖ < ζ := fun _ => hf.mem_toFinset
  refine ⟨T, hT, ?_⟩
  have hz : ∀ x ∉ T, Y.indicator (fun y => K1 ‖y‖) x = 0 := by
    intro x hx
    by_cases h : x ∈ Y
    · rw [Set.indicator_of_mem h]
      exact K1_zero (le_of_not_gt fun hlt => hx ((hT x).2 ⟨h, hlt⟩))
    · exact Set.indicator_of_notMem h _
  rw [tsum_subtype Y (fun y => K1 ‖y‖), tsum_eq_sum (s := T) hz]
  exact sum_congr rfl fun x hx => Set.indicator_of_mem ((hT x).1 hx).1 _

/-- A finite set with norms in `[2, ζ)`, mutual distances at least `2` and `Σ K₁ ≥ 24` is a set of
24 points of norm `2`: with at most 24 points, `Σ G ≤ |T| ≤ 24` excludes the other cases
(`lem_toG`); with 25 to 32 points, Theorem 3.1 and Theorem 6.12 give `Σ K₁ < 24`; with 33 or more,
Proposition 3.8 does. -/
theorem count_finset_ge_24_rigid (hnear : PropNear) (hmixed : PropMixed)
    (h33 : Prop33) (hcases : ThmCases) (T : Finset E4)
    (hr : ∀ y ∈ T, 2 ≤ ‖y‖ ∧ ‖y‖ < ζ) (hs : SepSet 2 T)
    (hw : 24 ≤ ∑ y ∈ T, K1 ‖y‖) :
    T.card = 24 ∧ ∀ y ∈ T, ‖y‖ = 2 := by
  have hb := ζ_bounds
  by_contra hnot
  by_cases hbig : 33 ≤ T.card
  · have hlt := h33 T hbig (fun y hy => ⟨(hr y hy).1, by linarith [(hr y hy).2]⟩) hs
    linarith
  have hG := lem_toG T hr hw hnot
  by_cases hsmall : T.card ≤ 24
  · have h1 : ∑ y ∈ T, G ‖y‖ ≤ T.card := by
      calc ∑ y ∈ T, G ‖y‖ ≤ ∑ _y ∈ T, (1 : ℝ) := sum_le_sum fun y hy => G_le_one (hr y hy).1
        _ = T.card := by simp
    have h2 : (T.card : ℝ) ≤ 24 := by exact_mod_cast hsmall
    linarith
  obtain ⟨y, hinj, hmono, hsum, hmem⟩ := exists_sorted T
  have hyr : ∀ i, 2 ≤ ‖y i‖ ∧ ‖y i‖ < ζ := fun i => hr _ (hmem i)
  have hys : Sep 2 y := fun i j hij => hs _ (hmem i) _ (hmem j) (hinj.ne hij)
  have he : ∑ i, K1 ‖y i‖ = ∑ x ∈ T, K1 ‖x‖ := hsum (fun x => K1 ‖x‖)
  have htab := thm_table hnear hmixed y hmono hyr hys (by rw [he]; exact hw) (by omega) (by omega)
  have hlt := hcases T.card _ htab y hmono hyr hys rfl
  rw [he] at hlt
  exact (not_lt_of_ge hw) hlt

/-- The equality clause of Theorem 1.4, with `Σ K₁ ≥ 24` in place of `Σ K₁ = 24`: exactly `24`
points of `Y` have norm `2`, and every other point has norm at least `ζ`. -/
theorem count_ge_24_rigid (hnear : PropNear) (hmixed : PropMixed)
    (h33 : Prop33) (hcases : ThmCases) (Y : Set E4)
    (hr : ∀ y ∈ Y, 2 ≤ ‖y‖) (hs : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → 2 ≤ dist x y)
    (hw : 24 ≤ ∑' y : Y, K1 ‖(y : E4)‖) :
    {y ∈ Y | ‖y‖ = 2}.ncard = 24 ∧ ∀ y ∈ Y, ‖y‖ ≠ 2 → ζ ≤ ‖y‖ := by
  obtain ⟨T, hT, he⟩ := count_support_sum hs
  rw [he] at hw
  obtain ⟨hc, hall⟩ := count_finset_ge_24_rigid hnear hmixed h33 hcases T
    (fun y hy => ⟨hr _ ((hT y).1 hy).1, ((hT y).1 hy).2⟩)
    (fun x hx y hy => hs x ((hT x).1 hx).1 y ((hT y).1 hy).1) hw
  have heq : {y ∈ Y | ‖y‖ = 2} = (T : Set E4) := by
    ext y
    constructor
    · rintro ⟨hy, h2⟩
      exact (hT y).2 ⟨hy, by rw [h2]; linarith [ζ_bounds.1]⟩
    · intro hy
      exact ⟨((hT y).1 hy).1, hall y hy⟩
  refine ⟨by rw [heq, Set.ncard_coe_finset, hc], ?_⟩
  exact fun y hy hne => le_of_not_gt fun hlt => hne (hall y ((hT y).2 ⟨hy, hlt⟩))

/-- The converse: if exactly `24` points of `Y` have norm `2` and every other point has norm at
least `ζ`, then `Σ K₁ = 24`. No separation is needed. -/
theorem count_eq_24_of_contacts (Y : Set E4) (hc : {y ∈ Y | ‖y‖ = 2}.ncard = 24)
    (hgap : ∀ y ∈ Y, ‖y‖ ≠ 2 → ζ ≤ ‖y‖) :
    ∑' y : Y, K1 ‖(y : E4)‖ = 24 := by
  have hf : {y ∈ Y | ‖y‖ = 2}.Finite :=
    Set.finite_of_ncard_ne_zero (by rw [hc]; norm_num)
  let T := hf.toFinset
  have hT : ∀ y, y ∈ T ↔ y ∈ Y ∧ ‖y‖ = 2 := fun _ => hf.mem_toFinset
  have hcard : T.card = 24 := (Set.ncard_eq_toFinset_card _ hf).symm.trans hc
  have hz : ∀ x ∉ T, Y.indicator (fun y => K1 ‖y‖) x = 0 := by
    intro x hx
    by_cases h : x ∈ Y
    · rw [Set.indicator_of_mem h]
      exact K1_zero (hgap x h fun he => hx ((hT x).2 ⟨h, he⟩))
    · exact Set.indicator_of_notMem h _
  rw [tsum_subtype Y (fun y => K1 ‖y‖), tsum_eq_sum (s := T) hz]
  calc
    _ = ∑ _x ∈ T, (1 : ℝ) := by
      apply sum_congr rfl
      intro x hx
      obtain ⟨hy, h2⟩ := (hT x).1 hx
      rw [Set.indicator_of_mem hy, h2, K1_two]
    _ = 24 := by simp [hcard]

end D4Packing.PackingBounds
