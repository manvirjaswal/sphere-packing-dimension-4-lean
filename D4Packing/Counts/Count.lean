/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Counts.TableProof

/-!
# The inequality of Theorem 1.4

The proof of Section 6.6, from Propositions 3.5, 3.7 and 3.8 and Theorem 6.12, through Theorem 3.1.
Also the fact, used for the equality case, that a finite set with `Σ K₁ ≥ 24` other than `24` points
of norm `2` has `Σ G > 24`.
-/

namespace D4Packing.PackingBounds

open Real Finset

/-- A set with mutual distances at least `2` meets every closed ball in a finite set. -/
theorem sep_inter_ball_finite {Y : Set E4} (hY : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → 2 ≤ dist y y')
    (r : ℝ) : (Y ∩ Metric.closedBall 0 r).Finite := by
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (0 : E4) r).totallyBounded 1 one_pos
  classical
  let f : E4 → E4 := fun y => if h : ∃ c ∈ t, y ∈ Metric.ball c 1 then Classical.choose h else y
  have hf : ∀ y ∈ Metric.closedBall (0 : E4) r, f y ∈ t ∧ y ∈ Metric.ball (f y) 1 := by
    intro y hy
    have h : ∃ c ∈ t, y ∈ Metric.ball c 1 := by
      have := hcov hy; simp only [Set.mem_iUnion] at this
      obtain ⟨c, hc, hyc⟩ := this; exact ⟨c, hc, hyc⟩
    simp only [f, dite_eq_left h]; exact Classical.choose_spec h
  apply Set.Finite.of_finite_image (f := f)
  · apply ht.subset; rintro _ ⟨y, hy, rfl⟩; exact (hf y hy.2).1
  · intro y hy y' hy' hyy'
    by_contra hne
    have h1 := (hf y hy.2).2; have h2 := (hf y' hy'.2).2
    rw [Metric.mem_ball] at h1 h2
    rw [hyy'] at h1
    have := hY y hy.1 y' hy'.1 hne
    have := dist_triangle_right y y' (f y')
    linarith

/-- A finite set of points with norms in `[2, ζ)` and `Σ K₁ ≥ 24` that is not a set of 24 points of
norm `2` has `Σ G > 24` (as `K₁ < G` above `2`, Lemma 2.1). -/
theorem lem_toG (Y' : Finset E4) (h2 : ∀ y ∈ Y', 2 ≤ ‖y‖ ∧ ‖y‖ < ζ)
    (hsum : 24 ≤ ∑ y ∈ Y', K1 ‖y‖) (hnot : ¬ (Y'.card = 24 ∧ ∀ y ∈ Y', ‖y‖ = 2)) :
    24 < ∑ y ∈ Y', G ‖y‖ := by
  have hb := ζ_bounds
  by_cases hex : ∃ y ∈ Y', 2 < ‖y‖
  · obtain ⟨y, hy, hy2⟩ := hex
    have hlt : K1 ‖y‖ < G ‖y‖ := K1_lt_G hy2 (by linarith [(h2 y hy).2])
    have := sum_lt_sum (fun x hx => K1_le_G (h2 x hx).1) ⟨y, hy, hlt⟩
    linarith
  · push Not at hex
    have hall : ∀ y ∈ Y', ‖y‖ = 2 := fun y hy => le_antisymm (hex y hy) (h2 y hy).1
    have hK : ∑ y ∈ Y', K1 ‖y‖ = Y'.card := by
      rw [sum_congr rfl (fun y hy => by rw [hall y hy, K1_two])]; simp
    have hG : ∑ y ∈ Y', G ‖y‖ = Y'.card := by
      rw [sum_congr rfl (fun y hy => by rw [hall y hy])]
      have : G 2 = 1 := by unfold G; norm_num
      simp [this]
    rw [hK] at hsum; rw [hG]
    have : Y'.card ≠ 24 := fun h => hnot ⟨h, hall⟩
    have h24 : (24 : ℝ) ≤ Y'.card := hsum
    have : 24 ≤ Y'.card := by exact_mod_cast h24
    have : 25 ≤ Y'.card := by omega
    exact_mod_cast (show (24 : ℝ) < Y'.card by exact_mod_cast this)

/-- Every finite set of points can be listed by nondecreasing norm. -/
theorem exists_sorted (T : Finset E4) :
    ∃ y : Fin T.card → E4, Function.Injective y ∧ Monotone (fun i => ‖y i‖) ∧
      (∀ f : E4 → ℝ, ∑ i, f (y i) = ∑ x ∈ T, f x) ∧ ∀ i, y i ∈ T := by
  set e := T.equivFin
  let f0 : Fin T.card → E4 := fun i => (e.symm i : E4)
  let σ := Tuple.sort (fun i => ‖f0 i‖)
  refine ⟨f0 ∘ σ, ?_, by exact Tuple.monotone_sort (fun i => ‖f0 i‖), ?_, fun i => (e.symm (σ i)).2⟩
  · intro i j h
    have : e.symm (σ i) = e.symm (σ j) := Subtype.ext h
    exact σ.injective (e.symm.injective this)
  · intro f
    calc ∑ i, f ((f0 ∘ σ) i) = ∑ i, f (f0 i) := Equiv.sum_comp σ (fun i => f (f0 i))
      _ = ∑ x : T, f x := Equiv.sum_comp e.symm (fun x : T => f x)
      _ = ∑ x ∈ T, f x := sum_coe_sort T f

/-- **Theorem 1.4, the inequality,** from Propositions 3.5, 3.7 and 3.8 and Theorem 6.12, as in
Section 6.6.
-/
theorem thm_count (hnear : PropNear) (hmixed : PropMixed) (h33 : Prop33) (hcases : ThmCases) :
    ThmCount := by
  intro Y hY2 hYsep
  have hb := ζ_bounds
  -- the points of positive weight
  have hfin : (Y ∩ Metric.closedBall 0 ζ).Finite := sep_inter_ball_finite hYsep ζ
  set T := hfin.toFinset.filter (fun y => ‖y‖ < ζ) with hT
  have hTmem : ∀ y, y ∈ T ↔ y ∈ Y ∧ ‖y‖ < ζ := by
    intro y; simp only [hT, mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff,
      Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.le⟩, h2⟩
  have hzero : ∀ x : E4, x ∉ T → Y.indicator (fun y => K1 ‖y‖) x = 0 := by
    intro x hx
    by_cases hxY : x ∈ Y
    · rw [Set.indicator_of_mem hxY]
      have : ζ ≤ ‖x‖ := by
        by_contra h; push Not at h; exact hx ((hTmem x).2 ⟨hxY, h⟩)
      exact K1_zero this
    · exact Set.indicator_of_notMem hxY _
  have hsupp : Function.support (fun y : Y => K1 ‖(y : E4)‖) ⊆ Subtype.val ⁻¹' (T : Set E4) := by
    intro y hy
    simp only [Function.mem_support] at hy
    by_contra h
    have := hzero y h
    rw [Set.indicator_of_mem y.2] at this
    exact hy this
  refine ⟨(T.finite_toSet.preimage Subtype.val_injective.injOn).subset hsupp, ?_⟩
  have htsum : ∑' y : Y, K1 ‖(y : E4)‖ = ∑ y ∈ T, K1 ‖y‖ := by
    rw [tsum_subtype Y (fun y => K1 ‖y‖), tsum_eq_sum (s := T) (fun b hb => hzero b hb)]
    apply sum_congr rfl
    intro x hx
    rw [Set.indicator_of_mem ((hTmem x).1 hx).1]
  rw [htsum]
  have hT2 : ∀ y ∈ T, 2 ≤ ‖y‖ ∧ ‖y‖ < ζ := fun y hy =>
    ⟨hY2 y ((hTmem y).1 hy).1, ((hTmem y).1 hy).2⟩
  have hTsep : SepSet 2 T := fun y hy y' hy' h =>
    hYsep y ((hTmem y).1 hy).1 y' ((hTmem y').1 hy').1 h
  have hK1le : ∀ y ∈ T, K1 ‖y‖ ≤ 1 := fun y hy =>
    (K1_le_G (hT2 y hy).1).trans (G_le_one (hT2 y hy).1)
  by_cases hsmall : T.card ≤ 24
  · calc ∑ y ∈ T, K1 ‖y‖ ≤ ∑ _y ∈ T, (1 : ℝ) := sum_le_sum hK1le
      _ = T.card := by simp
      _ ≤ 24 := by exact_mod_cast hsmall
  by_contra hgt; push Not at hgt
  by_cases hbig : 33 ≤ T.card
  · have := h33 T hbig (fun y hy => ⟨(hT2 y hy).1, by linarith [(hT2 y hy).2]⟩) hTsep
    linarith
  push Not at hsmall hbig
  obtain ⟨y, hyinj, hymono, hysum, hyT⟩ := exists_sorted T
  have hyr : ∀ i, 2 ≤ ‖y i‖ ∧ ‖y i‖ < ζ := fun i => hT2 _ (hyT i)
  have hysep : Sep 2 y := fun i j hij => hTsep _ (hyT i) _ (hyT j) (fun h => hij (hyinj h))
  have hKsum : ∑ i, K1 ‖y i‖ = ∑ x ∈ T, K1 ‖x‖ := hysum (fun x => K1 ‖x‖)
  have htab := thm_table hnear hmixed y hymono hyr hysep (by rw [hKsum]; exact hgt.le) (by omega)
    (by omega)
  have := hcases T.card _ htab y hymono hyr hysep rfl
  rw [hKsum] at this
  linarith

end D4Packing.PackingBounds
