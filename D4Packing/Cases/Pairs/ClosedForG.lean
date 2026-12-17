/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.TwentyTwo

/-!
# The pairs closed for `G` (Section E.3)

The pairs `(27,20)` and `(28,20)` of Table 1: `Σ G < 24`, hence `Σ K₁ < 24`, through Lemma 6.3 with
the steps of Section E.3 and Table 5 (`gsteps_false`), and Lemma 6.4 for the branch of `(27,20)`
with `s₂₇ ≥ 2.35`.
-/

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

/-- A term of `L` against the loss of `G`, from `G(a) − G(s) = (s − a)(5.28 − a − s)/0.64²` on
`[a, s] ⊂ (−∞, 2.64]` (Section E.3). -/
theorem G_term_le_loss {a v s d T : ℝ} (has : a ≤ s) (hsv : s ≤ v) (hv : v ≤ 2.64) (hd : 0 < d)
    (hT : 0 < T)
    (hreq : 0.4096 * T ≤ d * (5.28 - a - v)) : (s - a) / d ≤ (G a - G s) / T := by
  have e : G a - G s = (s - a) * (5.28 - a - s) / 0.4096 := by
    rw [G_eq (by linarith), G_eq (by linarith)]; ring
  rw [e, div_le_div_iff₀ hd hT]
  have h1 : 0.4096 * T ≤ d * (5.28 - a - s) := by nlinarith [mul_nonneg hd.le (sub_nonneg.2 hsv)]
  have h2 : (s - a) * (0.4096 * T) ≤ (s - a) * (d * (5.28 - a - s)) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have e2 : (s - a) * (5.28 - a - s) / 0.4096 * d = (s - a) * (d * (5.28 - a - s)) / 0.4096 :=
      by ring
  rw [e2, le_div_iff₀ (by norm_num)]
  linarith

/-- The steps for `G` (Section E.3): if the losses `G(a_r) − G(s_i)` from `a₀ = 2` and `a₁ = 2.115`
add up to at most `T` and `d_r(5.28 − a_r − v_r) ≥ 0.64² T`, then `L ≤ 1`, so the system of Lemma
6.3 has a solution, against its certificate. -/
theorem gsteps_false {n : ℕ} (N : ℕ) (z : Fin n → E4) (v1 d0 d1 T : ℝ)
    (hY : Classes z (cls2 N) (f2 2 2.115) (f2 2.11525 v1))
    (hv1 : v1 ≤ 2.64) (hd0 : 0 < d0) (hd1 : 0 < d1) (hT : 0 < T)
    (hreq0 : 0.4096 * T ≤ d0 * (5.28 - 2 - 2.11525)) (hreq1 : 0.4096 * T ≤ d1 * (5.28 - 2.115 - v1))
    (hn : 1 ≤ ∑ i, stepH (f2 2 2.115) (f2 2.11525 v1) (f2 d0 d1) (cls2 (n := n) N i))
    (hloss : ∑ i, (G (f2 2 2.115 (cls2 (n := n) N i)) - G ‖z i‖) ≤ T)
    (C : ¬ StepSolvable (cls2 (n := n) N) (f2 2 2.115) (f2 2.11525 v1) (f2 d0 d1)) : False := by
  have hd : ∀ r, 0 < f2 d0 d1 r := fun r => by unfold f2; split <;> assumption
  apply C
  apply stepSolvable_of z (cls2 N) _ _ _ hY hd hn
  have hterm : ∀ i, (‖z i‖ - f2 2 2.115 (cls2 N i)) / f2 d0 d1 (cls2 N i) ≤
      (G (f2 2 2.115 (cls2 N i)) - G ‖z i‖) / T := by
    intro i
    have hm := hY.mem_lo i
    have hM := hY.mem_hi i
    rcases cls2_cases N i with hr | hr <;> rw [hr] at hm hM ⊢ <;>
      simp only [f2, Fin.isValue, ↓reduceIte, one_ne_zero] at hm hM ⊢
    · exact G_term_le_loss hm hM (by norm_num) hd0 hT hreq0
    · exact G_term_le_loss hm hM hv1 hd1 hT hreq1
  unfold stepL
  refine (sum_le_sum (fun i _ => hterm i)).trans ?_
  rw [← sum_div, div_le_one hT]
  exact hloss

theorem G_two : G 2 = 1 := by rw [G_eq (by norm_num)]; norm_num
theorem G_2115 : G 2.115 = 11025 / 16384 := by rw [G_eq (by norm_num)]; norm_num

theorem classes20 {n : ℕ} {w : ℝ} (y : Fin n → E4) (hsep : Sep 2 y)
    (hin : ∀ i : Fin n, i.val < 20 → 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.11525)
    (hout : ∀ i : Fin n, 20 ≤ i.val → 2.115 ≤ ‖y i‖ ∧ ‖y i‖ ≤ w) (hw : w ≤ 2.64)
        (hw2 : 2.11525 ≤ w) :
    Classes y (cls2 20) (f2 2 2.115) (f2 2.11525 w) := by
  have hwin : ∀ i : Fin n, f2 2 2.115 (cls2 20 i) ≤ ‖y i‖ ∧ ‖y i‖ ≤ f2 2.11525 w (cls2 20 i) := by
    intro i
    by_cases h : i.val < 20
    · have hc : cls2 (n := n) 20 i = 0 := by unfold cls2; rw [ite_eq_left h]
      rw [hc]; simp only [f2, ↓reduceIte]; exact hin i h
    · have hc : cls2 (n := n) 20 i = 1 := by unfold cls2; rw [ite_eq_right h]
      rw [hc]; simp only [f2, Fin.isValue, one_ne_zero, ↓reduceIte]; exact hout i (by omega)
  exact { sep := hsep
          win_lo := fun r => by unfold f2; split <;> norm_num
          win_le := fun r => by unfold f2; split <;> linarith
          win_hi := fun r => by unfold f2; split <;> linarith
          mem_lo := fun i => (hwin i).1
          mem_hi := fun i => (hwin i).2 }

theorem sum_loss_cls2 {n : ℕ} (N : ℕ) (hN : N ≤ n) (z : Fin n → E4) :
    ∑ i, (G (f2 2 2.115 (cls2 N i)) - G ‖z i‖) = N + (n - N : ℕ) * (11025 / 16384) - ∑ i,
        G ‖z i‖ := by
  rw [sum_sub_distrib, sum_cls2 hN (fun r => G (f2 2 2.115 r))]
  simp only [f2, Fin.isValue, ↓reduceIte, one_ne_zero, G_two, G_2115]; ring

/-! ### (27, 20) -/

/-- The certificates of `(27,20)` exclude the systems of Lemma 6.3 with the 20 inner points in class
`0` (window `[2, 2.11525]`) and: 7 points in class `1` with window `[2.115, 2.35]` and steps
`0.25017`, `0.35753`; 6 points in class `1` with window `[2.115, 2.64]` and steps `0.0844`,
`0.128`. -/
def Check2720 : Prop :=
  ¬ StepSolvable (cls2 (n := 27) 20) (f2 2 2.115) (f2 2.11525 2.35) (f2 0.25017 0.35753) ∧
  ¬ StepSolvable (cls2 (n := 26) 20) (f2 2 2.115) (f2 2.11525 2.64) (f2 0.0844 0.128)

/-- The pair (27,20), closed for `G`: `Σ G < 23.999`, hence `Σ K₁ < 24` (for `s₂₇ ≥ 2.35`, Lemma 6.4
is applied on the box measured from `2` and `2.115`, with the bound `23.79112` in place of the
paper's `23.78998` on the box from `ρ`). -/
theorem pair_27_20 (C : Check2720) : PairBound 27 20 := by
  intro y hmono hnorm hsep hN
  obtain ⟨hin, hout⟩ := windows_of_sorted y hmono 20 hN hnorm
  have hle : ∀ i j : Fin 27, i.val ≤ j.val → ‖y i‖ ≤ ‖y j‖ := fun i j h =>
      hmono (Fin.mk_le_mk.mpr h)
  suffices hG : ∑ i, G ‖y i‖ < 23.999 by
    have := sum_le_sum (fun i _ => K1_le_G (hnorm i).1 : ∀ i ∈ univ, K1 ‖y i‖ ≤ G ‖y i‖); linarith
  rcases le_or_gt ‖y (Fin.last 26)‖ 2.35 with c1 | c1
  · by_contra hc
    push Not at hc
    have hY := classes20 y hsep hin (fun i hi => ⟨by linarith [(hout i hi).1],
      le_trans (hle i (Fin.last 26) (by have := i.isLt; simp only [Fin.val_last]; omega)) c1⟩)
          (by norm_num) (by norm_num)
    refine gsteps_false 20 y 2.35 0.25017 0.35753 (20 + 7 * (11025 / 16384) - 23.999) hY
        (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ C.1
    · rw [sum_cls2 (by norm_num) (stepH (f2 2 2.115) (f2 2.11525 2.35) (f2 0.25017 0.35753))]
      unfold stepH f2; norm_num [min_def]
    · rw [sum_loss_cls2 20 (by norm_num) y]; push_cast; linarith
  · -- omit the point of largest norm; Lemma 6.4 for the other 26
    set z : Fin 26 → E4 := fun i => y i.castSucc with hz
    have hsplit : ∑ i, G ‖y i‖ = ∑ i, G ‖z i‖ + G ‖y (Fin.last 26)‖ := Fin.sum_univ_castSucc _
    have hGl : G ‖y (Fin.last 26)‖ ≤ G 2.35 := G_antitone c1.le
    have hG235 : G 2.35 = ((2.64 - 2.35) / 0.64) ^ 2 := G_eq (by norm_num)
    have hsepz : Sep 2 z := fun i j hij => hsep _ _ (fun h => hij (Fin.castSucc_injective _ h))
    have hY := classes20 (w := 2.64) z hsepz (fun i hi => hin i.castSucc hi)
        (fun i hi => ⟨by linarith [(hout i.castSucc hi).1],
      by linarith [(hout i.castSucc hi).2]⟩) (by norm_num) (by norm_num)
    have hd : ∀ r, 0 < f2 0.0844 0.128 r := fun r => by unfold f2; split <;> norm_num
    have hn : 1 ≤ ∑ i : Fin 26,
        stepH (f2 2 2.115) (f2 2.11525 2.64) (f2 0.0844 0.128) (cls2 20 i) := by
      rw [sum_cls2 (by norm_num) (stepH (f2 2 2.115) (f2 2.11525 2.64) (f2 0.0844 0.128))]
      unfold stepH f2; norm_num [min_def]
    have hL := steps_close z (cls2 20) _ _ _ hY hd hn C.2
    obtain ⟨t', ht', hfin⟩ := finite_apply (fun i => ‖z i‖) (cls2 20) (f2 2 2.115) (f2 2.11525 2.64)
      (f2 0.0844 0.128) G (fun i => hd _) (fun i => by unfold f2; split <;> norm_num)
      (fun i => ⟨hY.mem_lo i, hY.mem_hi i⟩)
      (fun i => G_convexOn.subset (Set.Icc_subset_Icc (hY.win_lo _) (hY.win_hi _)) (convex_Icc _ _))
      (fun i => G_antitone.antitoneOn _) (fun i => G_continuous.continuousOn) hL.le
    set c : Fin 2 → ℝ := fun r => (f2 2.11525 2.64 r - f2 2 2.115 r) / f2 0.0844 0.128 r with hc
    set W : Fin 2 → ℝ → ℝ := fun r t => G (f2 2 2.115 r + f2 0.0844 0.128 r * t) with hW
    obtain ⟨i0, hi0⟩ := vert_split _ _ t' ht'
    have hcne : ∀ r, c r ≠ 0 := fun r => by simp only [hc]; unfold f2; split <;> norm_num
    obtain ⟨hsumt, hsumW⟩ := vertex_counts (cls2 20) c hcne W t' i0 hi0
    have hbox := ht'.1
    have hsum1 := ht'.2.1
    rw [← add_sum_erase univ t' (mem_univ i0), hsumt, Fin.sum_univ_two] at hsum1
    have hval : ∑ i, G (f2 2 2.115 (cls2 20 i) + f2 0.0844 0.128 (cls2 20 i) * t' i) =
        W (cls2 20 i0) (t' i0) + ∑ i ∈ univ.erase i0, W (cls2 20 i) (t' i) :=
      (add_sum_erase univ _ (mem_univ i0)).symm
    rw [hval, hsumW, Fin.sum_univ_two, card_erase_cls2 (by norm_num) i0 0,
      card_erase_cls2 (by norm_num) i0 1] at hfin
    set M0 := ((univ.erase i0).filter (fun i => cls2 20 i = 0 ∧ t' i = c 0)).card
    set M1 := ((univ.erase i0).filter (fun i => cls2 20 i = 1 ∧ t' i = c 1)).card
    have hc0 : c 0 = 11525 / 8440 := by simp only [hc]; unfold f2; norm_num
    have hc1 : c 1 = 525 / 128 := by simp only [hc]; unfold f2; norm_num
    have ht0 : 0 ≤ t' i0 := (hbox i0).1
    rw [hc0, hc1] at hsum1
    have hM0 : M0 = 0 := by
      by_contra h
      have : (1 : ℝ) ≤ M0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      have : (0 : ℝ) ≤ M1 := Nat.cast_nonneg _
      nlinarith
    have hM1 : M1 = 0 := by
      by_contra h
      have : (1 : ℝ) ≤ M1 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      have : (0 : ℝ) ≤ M0 := Nat.cast_nonneg _
      nlinarith
    rw [hM0, hM1] at hsum1 hfin
    have ht : t' i0 = 1 := by simp only [Nat.cast_zero, zero_mul, add_zero] at hsum1; linarith
    simp only [hW, ht] at hfin
    set SG := ∑ i, G ‖z i‖ with hSG
    have hbound : SG ≤ 23.7911166015625 := by
      rcases cls2_cases 20 i0 with hr | hr <;> simp only [hr] at hfin <;>
        simp only [f2, G, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one] at hfin <;>
        norm_num [max_def] at hfin <;> linarith
    have h235 : G 2.35 = 0.205322265625 := by rw [hG235]; norm_num
    linarith [hsplit, hGl, hbound, h235]

/-! ### (28, 20) -/

/-- The certificates of `(28,20)` (Table 5) exclude the systems of Lemma 6.3 with the 20 inner
points in class `0` (window `[2, 2.11525]`, step `d₀` from `2`) and `m` points in class `1` (window
`[2.115, v₁]`, step `d₁` from `2.115`), for the three branches `(m, d₀, d₁, v₁)` of Table 5. -/
def Check2820 : Prop :=
  ¬ StepSolvable (cls2 (n := 28) 20) (f2 2 2.115) (f2 2.11525 2.42) (f2 0.4864564 0.760537) ∧
  ¬ StepSolvable (cls2 (n := 27) 20) (f2 2 2.115) (f2 2.11525 2.34) (f2 0.2913716 0.4113637) ∧
  ¬ StepSolvable (cls2 (n := 26) 20) (f2 2 2.115) (f2 2.11525 2.2912661) (f2 0.1322255 0.1762661)

/-- The pair (28,20), closed for `G` in the three branches of Table 5: `Σ G < 24`, hence
`Σ K₁ < 24`. -/
theorem pair_28_20 (C : Check2820) : PairBound 28 20 := by
  intro y hmono hnorm hsep hN
  obtain ⟨hin, hout⟩ := windows_of_sorted y hmono 20 hN hnorm
  have hle : ∀ i j : Fin 28, i.val ≤ j.val → ‖y i‖ ≤ ‖y j‖ := fun i j h =>
      hmono (Fin.mk_le_mk.mpr h)
  suffices hG : ∑ i, G ‖y i‖ < 24 by
    have := sum_le_sum (fun i _ => K1_le_G (hnorm i).1 : ∀ i ∈ univ, K1 ‖y i‖ ≤ G ‖y i‖); linarith
  by_contra hc
  push Not at hc
  obtain ⟨C1, C2, C3⟩ := C
  have hG242 : G 2.42 = 121 / 1024 := by rw [G_eq (by norm_num)]; norm_num
  have hG234 : G 2.34 = 225 / 1024 := by rw [G_eq (by norm_num)]; norm_num
  set s28 := ‖y (Fin.last 27)‖
  set s27 := ‖y ⟨26, by norm_num⟩‖
  rcases le_or_gt s28 2.42 with b1 | b1
  · -- branch 1: `s₂₈ ≤ 2.42`
    have hY := classes20 y hsep hin (fun i hi => ⟨by linarith [(hout i hi).1],
      le_trans (hle i (Fin.last 27) (by have := i.isLt; simp only [Fin.val_last]; omega)) b1⟩)
          (by norm_num) (by norm_num)
    refine gsteps_false 20 y 2.42 0.4864564 0.760537 (2833 / 2048) hY (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ C1
    · rw [sum_cls2 (by norm_num) (stepH (f2 2 2.115) (f2 2.11525 2.42) (f2 0.4864564 0.760537))]
      unfold stepH f2; norm_num [min_def]
    · rw [sum_loss_cls2 20 (by norm_num) y]; push_cast; linarith
  set z : Fin 27 → E4 := fun i => y i.castSucc with hz
  have hsplit : ∑ i, G ‖y i‖ = ∑ i, G ‖z i‖ + G s28 := Fin.sum_univ_castSucc _
  have hG28 : G s28 ≤ 121 / 1024 := hG242 ▸ G_antitone b1.le
  have hsepz : Sep 2 z := fun i j hij => hsep _ _ (fun h => hij (Fin.castSucc_injective _ h))
  rcases le_or_gt s27 2.34 with b2 | b2
  · -- branch 2: `s₂₈ ≥ 2.42`, `s₂₇ ≤ 2.34`; omit the point of largest norm
    have hY := classes20 (w := 2.34) z hsepz (fun i hi => hin i.castSucc hi)
        (fun i hi => ⟨by linarith [(hout i.castSucc hi).1],
      le_trans (hle i.castSucc ⟨26, by norm_num⟩
          (by have := i.isLt; simp only [Fin.val_castSucc]; omega)) b2⟩) (by norm_num) (by norm_num)
    refine gsteps_false 20 z 2.34 0.2913716 0.4113637 (13575 / 16384) hY (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ C2
    · rw [sum_cls2 (by norm_num) (stepH (f2 2 2.115) (f2 2.11525 2.34) (f2 0.2913716 0.4113637))]
      unfold stepH f2; norm_num [min_def]
    · rw [sum_loss_cls2 20 (by norm_num) z]; push_cast; linarith
  · -- branch 3: `s₂₈ ≥ 2.42`, `s₂₇ ≥ 2.34`; omit the two points of largest norm
    set x : Fin 26 → E4 := fun i => z i.castSucc with hx
    have hsplit2 : ∑ i, G ‖z i‖ = ∑ i, G ‖x i‖ + G s27 := Fin.sum_univ_castSucc _
    have hG27 : G s27 ≤ 225 / 1024 := hG234 ▸ G_antitone b2.le
    have hsepx : Sep 2 x := fun i j hij => hsepz _ _ (fun h => hij (Fin.castSucc_injective _ h))
    have hT : (3075 / 8192 : ℝ) = 20 + 6 * (11025 / 16384) + (121 / 1024 + 225 / 1024) - 24 := by
        norm_num
    -- the losses of the retained points add up to at most `T`
    have hloss : ∑ i, (G (f2 2 2.115 (cls2 20 i)) - G ‖x i‖) ≤ 3075 / 8192 := by
      rw [sum_loss_cls2 20 (by norm_num) x]; push_cast; linarith
    -- so every retained outer norm is at most `v₁ = 2.2912661`
    have hsmall : ∀ i : Fin 26, 20 ≤ i.val → ‖x i‖ ≤ 2.2912661 := by
      intro i hi
      by_contra hgt
      push Not at hgt
      have hcl : cls2 (n := 26) 20 i = 1 := by unfold cls2; rw [ite_eq_right (by omega)]
      have hnn : ∀ j : Fin 26, 0 ≤ G (f2 2 2.115 (cls2 20 j)) - G ‖x j‖ := by
        intro j
        by_cases h : j.val < 20
        · have hc : cls2 (n := 26) 20 j = 0 := by unfold cls2; rw [ite_eq_left h]
          rw [hc]; simp only [f2, ↓reduceIte]
          exact sub_nonneg.2 (G_antitone (hin j.castSucc.castSucc h).1)
        · have hc : cls2 (n := 26) 20 j = 1 := by unfold cls2; rw [ite_eq_right h]
          rw [hc]; simp only [f2, Fin.isValue, one_ne_zero, ↓reduceIte]
          exact sub_nonneg.2 (G_antitone
              (by linarith [(hout j.castSucc.castSucc (by simp only [Fin.val_castSucc]; omega)).1]))
      have h1 := single_le_sum (f := fun j => G (f2 2 2.115 (cls2 20 j)) - G ‖x j‖)
          (fun j _ => hnn j) (mem_univ i)
      have h1' : G (f2 2 2.115 (cls2 20 i)) - G ‖x i‖ ≤ 3075 / 8192 := le_trans h1 hloss
      rw [hcl] at h1'
      simp only [f2, Fin.isValue, one_ne_zero, ↓reduceIte] at h1'
      have h2 : G ‖x i‖ ≤ G 2.2912661 := G_antitone hgt.le
      have h3 : G 2.2912661 = ((2.64 - 2.2912661) / 0.64) ^ 2 := G_eq (by norm_num)
      rw [G_2115] at h1'
      rw [h3] at h2
      have : 11025 / 16384 - ((2.64 - 2.2912661) / 0.64) ^ 2 > (3075 / 8192 : ℝ) := by norm_num
      linarith
    have hY := classes20 x hsepx (fun i hi => hin i.castSucc.castSucc hi)
        (fun i hi => ⟨by linarith [(hout i.castSucc.castSucc hi).1],
      hsmall i hi⟩) (by norm_num) (by norm_num)
    refine gsteps_false 20 x 2.2912661 0.1322255 0.1762661 (3075 / 8192) hY (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ hloss C3
    rw [sum_cls2 (by norm_num) (stepH (f2 2 2.115) (f2 2.11525 2.2912661) (f2 0.1322255 0.1762661))]
    unfold stepH f2; norm_num [min_def]

end D4Packing.CasePairs
