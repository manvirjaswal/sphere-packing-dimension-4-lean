/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.StepsClose
import D4Packing.Cases.Pairs.Chord

/-!
# Lemma 6.6

Lemma 6.6 (`lem_2302`) from its certificate (`Check2302`), through Lemma 6.3 for the steps and Lemma
6.4 for the bound on `Σ G`.
-/

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

/-- The lower window ends of Lemma 6.6: `2` for the 23 points, `2.115` for the two others. -/
noncomputable def a2302 (r : Fin 2) : ℝ := if r = 0 then 2 else 2.115
/-- The upper window ends of Lemma 6.6: `2.11525` and `2.64`. -/
noncomputable def v2302 (r : Fin 2) : ℝ := if r = 0 then 2.11525 else 2.64
/-- The steps of Lemma 6.6: `0.12162` and `0.159`. -/
noncomputable def d2302 (r : Fin 2) : ℝ := if r = 0 then 0.12162 else 0.159

/-- The certificate of Lemma 6.6 excludes the system of Lemma 6.3 for 23 points in class `0` and two
in class `1`, with the windows and steps of Lemma 6.6. -/
def Check2302 : Prop := ¬ StepSolvable (cls2 (n := 25) 23) a2302 v2302 d2302

/-! ### Class counts for `cls2` -/

theorem card_cls2 {n N : ℕ} (hN : N ≤ n) (r : Fin 2) :
    (univ.filter (fun i : Fin n => cls2 N i = r)).card = if r = 0 then N else n - N := by
  have h0 : univ.filter (fun i : Fin n => cls2 N i = 0) =
      univ.filter (fun i : Fin n => i.val < N) := by
    ext i; simp [cls2]
  have h1 : univ.filter (fun i : Fin n => cls2 N i = 1) =
      univ.filter (fun i : Fin n => ¬ i.val < N) := by
    ext i; simp only [mem_filter, mem_univ, true_and, cls2]; by_cases h : i.val < N <;>
        simp [h] <;> omega
  have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun i : Fin n => i.val < N)
  rw [card_filter_val_lt hN, card_univ, Fintype.card_fin] at hc
  rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with h | h <;> subst h
  · rw [h0, card_filter_val_lt hN]; simp
  · rw [h1, if_neg (by decide)]; omega

theorem card_erase_cls2 {n N : ℕ} (hN : N ≤ n) (i0 : Fin n) (r : Fin 2) :
    (((univ.erase i0).filter (fun i : Fin n => cls2 N i = r)).card : ℝ) =
      (if r = 0 then (N : ℝ) else ((n - N : ℕ) : ℝ)) - if cls2 N i0 = r then 1 else 0 := by
  rw [filter_erase]
  by_cases h : cls2 N i0 = r
  · rw [card_erase_of_mem (by simp [h]), if_pos h]
    have hpos : 0 < (univ.filter (fun i : Fin n => cls2 N i = r)).card :=
        card_pos.mpr ⟨i0, by simp [h]⟩
    rw [Nat.cast_sub hpos, card_cls2 hN r]
    by_cases hr : r = 0 <;> simp [hr]
  · rw [erase_eq_of_notMem (by simp [h]), card_cls2 hN r, if_neg h]; split <;> simp

/-- `L` of Lemma 6.3 in the form printed in Lemma 6.6. -/
theorem L2302_eq (y : Fin 25 → E4) :
    stepL y (cls2 23) a2302 d2302 = ∑ i ∈ univ.filter (fun i : Fin 25 => i.val < 23),
        (‖y i‖ - 2) / 0.12162 +
      ∑ i ∈ univ.filter (fun i : Fin 25 => ¬ i.val < 23), (‖y i‖ - 2.115) / 0.159 := by
  unfold stepL
  rw [← sum_filter_add_sum_filter_not univ (fun i : Fin 25 => i.val < 23)]
  congr 1 <;> refine sum_congr rfl fun i hi =>
      ?_ <;> simp only [mem_filter, mem_univ, true_and] at hi <;>
    simp [cls2, a2302, d2302, hi]

/-- **Lemma 6.6.** Let 23 points of `ℝ⁴` have norms in `[2, 2.11525]` and two more have norms in
`[2.115, 2.64]`, all at mutual distances at least `2`. Then
`Σ_{i ≤ 23} (s_i − 2)/0.12162 + Σ_{i = 24, 25} (s_i − 2.115)/0.159 > 1`, and `Σ G < 24 − 1/62500`.
The paper states `Σ G < 24`; this theorem proves the stronger bound. (From `Check2302`; the first 23
points are those of the first kind.) -/
theorem lem_2302 (C : Check2302) (y : Fin 25 → E4) (hsep : Sep 2 y)
    (hin : ∀ i : Fin 25, i.val < 23 → 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.11525)
    (hout : ∀ i : Fin 25, 23 ≤ i.val → 2.115 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.64) :
    1 < ∑ i ∈ univ.filter (fun i : Fin 25 => i.val < 23), (‖y i‖ - 2) / 0.12162 +
      ∑ i ∈ univ.filter (fun i : Fin 25 => ¬ i.val < 23), (‖y i‖ - 2.115) / 0.159 ∧
    ∑ i, G ‖y i‖ < 24 - 1 / 62500 := by
  have hwin : ∀ i : Fin 25, a2302 (cls2 23 i) ≤ ‖y i‖ ∧ ‖y i‖ ≤ v2302 (cls2 23 i) := by
    intro i; unfold cls2 a2302 v2302
    by_cases h : i.val < 23
    · simp only [h, ↓reduceIte]; exact hin i h
    · simp only [h, ↓reduceIte, Fin.isValue, one_ne_zero]; exact hout i (by omega)
  have hY : Classes y (cls2 23) a2302 v2302 :=
    { sep := hsep
      win_lo := fun r => by unfold a2302; split <;> norm_num
      win_le := fun r => by unfold a2302 v2302; split <;> norm_num
      win_hi := fun r => by unfold v2302; split <;> norm_num
      mem_lo := fun i => (hwin i).1
      mem_hi := fun i => (hwin i).2 }
  have hd : ∀ r, 0 < d2302 r := fun r => by unfold d2302; split <;> norm_num
  have hn : 1 ≤ ∑ i : Fin 25, stepH a2302 v2302 d2302 (cls2 23 i) := by
    rw [sum_cls2 (by norm_num) (stepH a2302 v2302 d2302)]
    unfold stepH a2302 v2302 d2302; norm_num
  have hL := steps_close y (cls2 23) a2302 v2302 d2302 hY hd hn C
  refine ⟨by rw [← L2302_eq]; exact hL, ?_⟩
  -- the bound on `Σ G` through Lemma 6.4
  obtain ⟨t', ht', hle⟩ := finite_apply (fun i => ‖y i‖) (cls2 23) a2302 v2302 d2302 G
      (fun i => hd _)
    (fun i => by unfold a2302 v2302; split <;> norm_num) hwin
    (fun i => G_convexOn.subset (Set.Icc_subset_Icc (hY.win_lo _) (hY.win_hi _)) (convex_Icc _ _))
    (fun i => G_antitone.antitoneOn _) (fun i => G_continuous.continuousOn) hL.le
  set c : Fin 2 → ℝ := fun r => (v2302 r - a2302 r) / d2302 r with hc
  set W : Fin 2 → ℝ → ℝ := fun r t => G (a2302 r + d2302 r * t) with hW
  obtain ⟨i0, hi0⟩ := vert_split _ _ t' ht'
  have hcne : ∀ r, c r ≠ 0 := fun r => by
      simp only [hc]; unfold a2302 v2302 d2302; split <;> norm_num
  obtain ⟨hsumt, hsumW⟩ := vertex_counts (cls2 23) c hcne W t' i0 hi0
  have hbox := ht'.1
  have hsum1 := ht'.2.1
  rw [← add_sum_erase univ t' (mem_univ i0), hsumt, Fin.sum_univ_two] at hsum1
  have hval : ∑ i, G (a2302 (cls2 23 i) + d2302 (cls2 23 i) * t' i) =
      W (cls2 23 i0) (t' i0) + ∑ i ∈ univ.erase i0, W (cls2 23 i) (t' i) :=
    (add_sum_erase univ _ (mem_univ i0)).symm
  rw [hval, hsumW, Fin.sum_univ_two, card_erase_cls2 (by norm_num) i0 0,
    card_erase_cls2 (by norm_num) i0 1] at hle
  set K0 := ((univ.erase i0).filter (fun i => cls2 23 i = 0 ∧ t' i = c 0)).card
  set K1 := ((univ.erase i0).filter (fun i => cls2 23 i = 1 ∧ t' i = c 1)).card
  have hc0 : c 0 = 11525 / 12162 := by simp only [hc]; unfold a2302 v2302 d2302; norm_num
  have hc1 : c 1 = 525 / 159 := by simp only [hc]; unfold a2302 v2302 d2302; norm_num
  have ht0 : 0 ≤ t' i0 := (hbox i0).1
  have ht1 : t' i0 ≤ c (cls2 23 i0) := (hbox i0).2
  rw [hc0, hc1] at hsum1
  have hK1 : K1 = 0 := by
    by_contra h
    have : (1 : ℝ) ≤ K1 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    have : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
    nlinarith
  have hK0 : K0 ≤ 1 := by
    by_contra h
    have : (2 : ℝ) ≤ K0 := by exact_mod_cast (show 2 ≤ K0 by omega)
    have : (0 : ℝ) ≤ K1 := Nat.cast_nonneg _
    nlinarith
  rw [hK1] at hsum1 hle
  simp only [hW] at hle
  set SG := ∑ i, G ‖y i‖ with hSG
  rcases cls2_cases 23 i0 with hr | hr <;> simp only [hr, hc0, hc1] at ht1 hle <;>
    interval_cases K0 <;> simp only [Nat.cast_zero, Nat.cast_one] at hsum1 hle
  · linarith
  · have ht : t' i0 = 1 - 11525 / 12162 := by linarith
    rw [ht] at hle
    simp only [a2302, d2302, G, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one] at hle
    norm_num [max_def] at hle
    linarith
  · have ht : t' i0 = 1 := by linarith
    rw [ht] at hle
    simp only [a2302, d2302, G, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one] at hle
    norm_num [max_def] at hle
    linarith
  · have ht : t' i0 = 1 - 11525 / 12162 := by linarith
    rw [ht] at hle
    simp only [a2302, d2302, G, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one] at hle
    norm_num [max_def] at hle
    linarith

end D4Packing.CasePairs
