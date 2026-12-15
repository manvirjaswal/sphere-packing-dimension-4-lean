/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.Pair2824

/-!
# Twenty-two inner points (Section E.4)

The pairs `(26,22)` to `(31,22)`: with `K⁽ʲ⁾` the sum of `K₁` over the inner points and the `j`
outer points of least norm, the bounds on `K⁽³⁾`, `K⁽⁴⁾` and `K⁽⁵⁾` through Lemmas 6.3 and 6.4 and
three certificates, then the ladder of Lemma E.1 (b) with Lemma 6.11 (`ladder22`, `pair_22`).
-/

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

/-! ### Tools -/

theorem inout_erase {N m : ℕ} {Y : Finset E4} (hY : InOut N m Y) {x : E4} (hx : x ∈ Y)
    (hxo : ρ < ‖x‖) :
    InOut N (m - 1) (Y.erase x) := by
  obtain ⟨hn, hs, hin, hout⟩ := hY
  refine ⟨fun y hy => hn y (Finset.mem_of_mem_erase hy), fun z hz w hw hzw =>
    hs z (Finset.mem_of_mem_erase hz) w (Finset.mem_of_mem_erase hw) hzw, ?_, ?_⟩
  · rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
    · exact hin
    · simp only [Finset.mem_filter, not_and, not_le]; intro _; exact hxo
  · rw [Finset.filter_erase, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hx, hxo⟩), hout]

/-- The chord of the convex `K₁` over `[a, v]`: the loss `K₁(a) − K₁(s)` is at least
`(s − a)(K₁(a) − K₁(v))/(v − a)`. -/
theorem K1_chord {a v s : ℝ} (ha : 2 ≤ a) (hav : a < v) (hs1 : a ≤ s) (hs2 : s ≤ v) :
    (s - a) * (K1 a - K1 v) ≤ (v - a) * (K1 a - K1 s) := by
  have hva : 0 < v - a := by linarith
  set l := (s - a) / (v - a) with hl
  have hl0 : 0 ≤ l := div_nonneg (by linarith) hva.le
  have hl1 : l ≤ 1 := by rw [hl, div_le_one hva]; linarith
  have hs : s = (1 - l) * a + l * v := by
    rw [hl]; first | (field_simp; ring) | field_simp
  have h := K1_convexOn.2 (Set.mem_Ici.2 ha) (Set.mem_Ici.2 (by linarith : (2 : ℝ) ≤ v))
    (by linarith : 0 ≤ 1 - l) hl0 (by ring)
  simp only [smul_eq_mul] at h
  rw [← hs] at h
  have e : s - a = l * (v - a) := by rw [hl, div_mul_cancel₀ _ hva.ne']
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left h hva.le]

/-- A term of `L` against the loss, when the step is at least the chord step
`(v − a)T/(K₁(a) − K₁(v))`. -/
theorem term_le_loss {a v s d T : ℝ} (ha : 2 ≤ a) (hav : a < v) (hs1 : a ≤ s) (hs2 : s ≤ v)
    (hd : 0 < d)
    (hT : 0 < T) (hdreq : (v - a) * T ≤ d * (K1 a - K1 v)) : (s - a) / d ≤ (K1 a - K1 s) / T := by
  rw [div_le_div_iff₀ hd hT]
  have hc := K1_chord ha hav hs1 hs2
  have hs0 : 0 ≤ s - a := by linarith
  have h1 : (s - a) * ((v - a) * T) ≤ (s - a) * (d * (K1 a - K1 v)) :=
      mul_le_mul_of_nonneg_left hdreq hs0
  have h2 : d * ((s - a) * (K1 a - K1 v)) ≤ d * ((v - a) * (K1 a - K1 s)) :=
      mul_le_mul_of_nonneg_left hc hd.le
  have h3 : (v - a) * ((s - a) * T) ≤ (v - a) * ((K1 a - K1 s) * d) := by nlinarith
  exact le_of_mul_le_mul_left h3 (by linarith)

/-! ### The three certificates -/

/-- The three certificates of Section E.4 exclude the systems of Lemma 6.3 with the 22 inner points
in class `0` (window `[2, 2.11525]`, from `2`) and `m` points in class `1` (from `2.115`): `m = 3`,
window `[2.115, 2.64]`, steps `0.04577`, `0.05688`; `m = 4`, window `[2.115, 2.42]`, steps
`0.24358`, `0.38082`; `m = 5`, window `[2.115, 2.43249]`, steps `0.3850791`, `0.7129518`. -/
def Check22 : Prop :=
  ¬ StepSolvable (cls2 (n := 22 + 3) 22) (f2 2 2.115) (f2 2.11525 2.64) (f2 0.04577 0.05688) ∧
  ¬ StepSolvable (cls2 (n := 22 + 4) 22) (f2 2 2.115) (f2 2.11525 2.42) (f2 0.24358 0.38082) ∧
  ¬ StepSolvable (cls2 (n := 22 + 5) 22) (f2 2 2.115) (f2 2.11525 2.43249) (f2 0.3850791 0.7129518)

theorem classes22 {m : ℕ} (y : Fin (22 + m) → E4) (hsep : Sep 2 y)
    (hin : ∀ i : Fin (22 + m), i.val < 22 → 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ ρ)
    (hout : ∀ i : Fin (22 + m), 22 ≤ i.val → ρ < ‖y i‖ ∧ ‖y i‖ < ζ) (w : ℝ) (hw : w ≤ 2.64)
        (hw2 : 2.115 < w)
    (hw' : ∀ i : Fin (22 + m), 22 ≤ i.val → ‖y i‖ ≤ w) :
    Classes y (cls2 22) (f2 2 2.115) (f2 2.11525 w) := by
  have hρ1 := ρ_gt
  have hρ2 := ρ_lt
  have hwin : ∀ i : Fin (22 + m),
      f2 2 2.115 (cls2 22 i) ≤ ‖y i‖ ∧ ‖y i‖ ≤ f2 2.11525 w (cls2 22 i) := by
    intro i
    by_cases h : i.val < 22
    · have hc : cls2 (n := 22 + m) 22 i = 0 := by unfold cls2; rw [if_pos h]
      rw [hc]; simp only [f2, ↓reduceIte]; exact ⟨(hin i h).1, by linarith [(hin i h).2]⟩
    · have hc : cls2 (n := 22 + m) 22 i = 1 := by unfold cls2; rw [if_neg h]
      rw [hc]; simp only [f2, Fin.isValue, one_ne_zero, ↓reduceIte]
      exact ⟨by linarith [(hout i (by omega)).1], hw' i (by omega)⟩
  exact { sep := hsep
          win_lo := fun r => by unfold f2; split <;> norm_num
          win_le := fun r => by unfold f2; split <;> linarith
          win_hi := fun r => by unfold f2; split <;> linarith
          mem_lo := fun i => (hwin i).1
          mem_hi := fun i => (hwin i).2 }

/-! ### `K⁽³⁾` -/

/-- `24 − K⁽³⁾ > 0.2607831` for 22 inner and three outer points (the paper gives `≥ 0.26078311`). -/
theorem bound22_3 (C : ¬ StepSolvable (cls2 (n := 22 + 3) 22) (f2 2 2.115) (f2 2.11525 2.64)
    (f2 0.04577 0.05688)) :
    ∀ Y, InOut 22 3 Y → ∑ y ∈ Y, K1 ‖y‖ < 24 - 0.2607831 := by
  intro Y hY
  obtain ⟨y, hsep, hin, hout, hmem, hsum⟩ := family_of_inout Y hY
  rw [hsum]
  have hζ := ζ_bounds
  have hY' := classes22 y hsep hin hout 2.64 (by norm_num) (by norm_num)
    (fun i hi => by linarith [(hout i hi).2])
  have hd : ∀ r, 0 < f2 0.04577 0.05688 r := fun r => by unfold f2; split <;> norm_num
  have hn : 1 ≤ ∑ i : Fin (22 + 3),
      stepH (f2 2 2.115) (f2 2.11525 2.64) (f2 0.04577 0.05688) (cls2 22 i) := by
    rw [sum_cls2 (by norm_num) (stepH (f2 2 2.115) (f2 2.11525 2.64) (f2 0.04577 0.05688))]
    unfold stepH f2; norm_num [min_def]
  have hL := steps_close y (cls2 22) _ _ _ hY' hd hn C
  obtain ⟨t', ht', hle⟩ := finite_apply (fun i => ‖y i‖) (cls2 22) (f2 2 2.115) (f2 2.11525 2.64)
    (f2 0.04577 0.05688) K1 (fun i => hd _) (fun i => by unfold f2; split <;> norm_num)
        (fun i => ⟨hY'.mem_lo i, hY'.mem_hi i⟩)
    (fun i => K1_convexOn.subset (fun x hx => Set.mem_Ici.mpr (le_trans (hY'.win_lo _) hx.1))
        (convex_Icc _ _))
    (fun i => K1_antitoneOn.mono (fun x hx => Set.mem_Ici.mpr (le_trans (hY'.win_lo _) hx.1)))
    (fun i => K1_continuous.continuousOn) hL.le
  set c : Fin 2 → ℝ := fun r => (f2 2.11525 2.64 r - f2 2 2.115 r) / f2 0.04577 0.05688 r with hc
  set W : Fin 2 → ℝ → ℝ := fun r t => K1 (f2 2 2.115 r + f2 0.04577 0.05688 r * t) with hW
  obtain ⟨i0, hi0⟩ := vert_split _ _ t' ht'
  have hcne : ∀ r, c r ≠ 0 := fun r => by simp only [hc]; unfold f2; split <;> norm_num
  obtain ⟨hsumt, hsumW⟩ := vertex_counts (cls2 22) c hcne W t' i0 hi0
  have hbox := ht'.1
  have hsum1 := ht'.2.1
  rw [← add_sum_erase univ t' (mem_univ i0), hsumt, Fin.sum_univ_two] at hsum1
  have hval : ∑ i, K1 (f2 2 2.115 (cls2 22 i) + f2 0.04577 0.05688 (cls2 22 i) * t' i) =
      W (cls2 22 i0) (t' i0) + ∑ i ∈ univ.erase i0, W (cls2 22 i) (t' i) :=
    (add_sum_erase univ _ (mem_univ i0)).symm
  rw [hval, hsumW, Fin.sum_univ_two, card_erase_cls2 (by norm_num) i0 0,
    card_erase_cls2 (by norm_num) i0 1] at hle
  set M0 := ((univ.erase i0).filter (fun i => cls2 22 i = 0 ∧ t' i = c 0)).card
  set M1 := ((univ.erase i0).filter (fun i => cls2 22 i = 1 ∧ t' i = c 1)).card
  have hc0 : c 0 = 11525 / 4577 := by simp only [hc]; unfold f2; norm_num
  have hc1 : c 1 = 4375 / 474 := by simp only [hc]; unfold f2; norm_num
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
  rw [hM0, hM1] at hsum1 hle
  have ht : t' i0 = 1 := by simp only [Nat.cast_zero, zero_mul, add_zero] at hsum1; linarith
  simp only [hW, ht] at hle
  set SK := ∑ i, K1 ‖y i‖ with hSK
  rcases cls2_cases 22 i0 with hr | hr <;> simp only [hr] at hle <;>
    simp only [f2, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one] at hle <;>
    simp (disch := norm_num) only [K1_P'] at hle <;> norm_num [P] at hle <;> linarith

/-! ### `K⁽⁴⁾` -/

/-- `24 − K⁽⁴⁾ ≥ 0.19730336` for 22 inner and four outer points with all outer norms at most
`2.42`. -/
theorem bound22_4R (C : ¬ StepSolvable (cls2 (n := 22 + 4) 22) (f2 2 2.115) (f2 2.11525 2.42)
    (f2 0.24358 0.38082)) :
    RungBound 22 4 0.174821 2.42 := by
  intro Y hY hR
  obtain ⟨y, hsep, hin, hout, hmem, hsum⟩ := family_of_inout Y hY
  rw [hsum]
  have hY' := classes22 y hsep hin hout 2.42 (by norm_num) (by norm_num)
    (fun i hi => hR _ (hmem i) (hout i hi).1)
  have hd : ∀ r, 0 < f2 0.24358 0.38082 r := fun r => by unfold f2; split <;> norm_num
  have hn : 1 ≤ ∑ i : Fin (22 + 4),
      stepH (f2 2 2.115) (f2 2.11525 2.42) (f2 0.24358 0.38082) (cls2 22 i) := by
    rw [sum_cls2 (by norm_num) (stepH (f2 2 2.115) (f2 2.11525 2.42) (f2 0.24358 0.38082))]
    unfold stepH f2; norm_num [min_def]
  have hL := steps_close y (cls2 22) _ _ _ hY' hd hn C
  obtain ⟨t', ht', hle⟩ := finite_apply (fun i => ‖y i‖) (cls2 22) (f2 2 2.115) (f2 2.11525 2.42)
    (f2 0.24358 0.38082) K1 (fun i => hd _) (fun i => by unfold f2; split <;> norm_num)
        (fun i => ⟨hY'.mem_lo i, hY'.mem_hi i⟩)
    (fun i => K1_convexOn.subset (fun x hx => Set.mem_Ici.mpr (le_trans (hY'.win_lo _) hx.1))
        (convex_Icc _ _))
    (fun i => K1_antitoneOn.mono (fun x hx => Set.mem_Ici.mpr (le_trans (hY'.win_lo _) hx.1)))
    (fun i => K1_continuous.continuousOn) hL.le
  set c : Fin 2 → ℝ := fun r => (f2 2.11525 2.42 r - f2 2 2.115 r) / f2 0.24358 0.38082 r with hc
  set W : Fin 2 → ℝ → ℝ := fun r t => K1 (f2 2 2.115 r + f2 0.24358 0.38082 r * t) with hW
  obtain ⟨i0, hi0⟩ := vert_split _ _ t' ht'
  have hcne : ∀ r, c r ≠ 0 := fun r => by simp only [hc]; unfold f2; split <;> norm_num
  obtain ⟨hsumt, hsumW⟩ := vertex_counts (cls2 22) c hcne W t' i0 hi0
  have hbox := ht'.1
  have hsum1 := ht'.2.1
  rw [← add_sum_erase univ t' (mem_univ i0), hsumt, Fin.sum_univ_two] at hsum1
  have hval : ∑ i, K1 (f2 2 2.115 (cls2 22 i) + f2 0.24358 0.38082 (cls2 22 i) * t' i) =
      W (cls2 22 i0) (t' i0) + ∑ i ∈ univ.erase i0, W (cls2 22 i) (t' i) :=
    (add_sum_erase univ _ (mem_univ i0)).symm
  rw [hval, hsumW, Fin.sum_univ_two, card_erase_cls2 (by norm_num) i0 0,
    card_erase_cls2 (by norm_num) i0 1] at hle
  set M0 := ((univ.erase i0).filter (fun i => cls2 22 i = 0 ∧ t' i = c 0)).card
  set M1 := ((univ.erase i0).filter (fun i => cls2 22 i = 1 ∧ t' i = c 1)).card
  have hc0 : c 0 = 11525 / 24358 := by simp only [hc]; unfold f2; norm_num
  have hc1 : c 1 = 30500 / 38082 := by simp only [hc]; unfold f2; norm_num
  have ht0 : 0 ≤ t' i0 := (hbox i0).1
  have ht1 : t' i0 ≤ c (cls2 22 i0) := (hbox i0).2
  rw [hc0, hc1] at hsum1
  have hM0 : M0 ≤ 2 := by
    by_contra h
    have : (3 : ℝ) ≤ M0 := by exact_mod_cast (show 3 ≤ M0 by omega)
    have : (0 : ℝ) ≤ M1 := Nat.cast_nonneg _
    nlinarith
  have hM1 : M1 ≤ 1 := by
    by_contra h
    have : (2 : ℝ) ≤ M1 := by exact_mod_cast (show 2 ≤ M1 by omega)
    have : (0 : ℝ) ≤ M0 := Nat.cast_nonneg _
    nlinarith
  simp only [hW] at hle
  set SK := ∑ i, K1 ‖y i‖ with hSK
  have ht := eq_sub_of_add_eq hsum1
  rw [ht] at hle ht0 ht1
  rcases cls2_cases 22 i0 with hr | hr <;> simp only [hr, hc0, hc1] at hle ht1 <;>
    interval_cases M0 <;> interval_cases M1 <;>
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hle ht0 ht1 <;>
    (try (norm_num at ht0 ht1; done)) <;>
    simp only [f2, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one] at hle <;>
    simp (disch := norm_num) only [K1_P'] at hle <;> norm_num [P] at hle <;> linarith

/-- `24 − K⁽⁴⁾ > 0.174821` for 22 inner and four outer points. -/
theorem bound22_4 (C3 : ¬ StepSolvable (cls2 (n := 22 + 3) 22) (f2 2 2.115) (f2 2.11525 2.64)
    (f2 0.04577 0.05688))
    (C4 : ¬ StepSolvable (cls2 (n := 22 + 4) 22) (f2 2 2.115) (f2 2.11525 2.42)
        (f2 0.24358 0.38082)) :
    ∀ Y, InOut 22 4 Y → ∑ y ∈ Y, K1 ‖y‖ < 24 - 0.174821 :=
  lem_removal 22 4 0.2607831 0.174821 2.42 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (bound22_3 C3)
    (bound22_4R C4) (by rw [K1_P (by norm_num) (by norm_num)]; unfold P; norm_num)

/-! ### `K⁽⁵⁾` -/

/-- `24 − K⁽⁵⁾ > 0.0997` for 22 inner and five outer points. -/
theorem bound22_5 (C : Check22) : ∀ Y, InOut 22 5 Y → ∑ y ∈ Y, K1 ‖y‖ < 24 - 0.0997 := by
  obtain ⟨C3, C4, C5⟩ := C
  have B4 := bound22_4 C3 C4
  intro Y hY
  by_contra hc
  push Not at hc
  have hρ1 := ρ_gt
  have hρ2 := ρ_lt
  have hk : K1 2.43249 < 0.075121 := by rw [K1_P (by norm_num) (by norm_num)]; unfold P; norm_num
  have hsmall : ∀ x ∈ Y, ρ < ‖x‖ → ‖x‖ < 2.43249 := by
    intro x hx hxo
    have h4 := B4 (Y.erase x) (inout_erase hY hx hxo)
    have hs := add_sum_erase Y (fun z => K1 ‖z‖) hx
    have : 0.075121 < K1 ‖x‖ := by linarith
    by_contra hge
    push Not at hge
    have := K1_anti (by norm_num : (2 : ℝ) ≤ 2.43249) hge
    linarith
  obtain ⟨y, hsep, hin, hout, hmem, hsum⟩ := family_of_inout Y hY
  rw [hsum] at hc
  have hY' := classes22 y hsep hin hout 2.43249 (by norm_num) (by norm_num)
    (fun i hi => (hsmall _ (hmem i) (hout i hi).1).le)
  have hd : ∀ r, 0 < f2 0.3850791 0.7129518 r := fun r => by unfold f2; split <;> norm_num
  have hn : 1 ≤ ∑ i : Fin (22 + 5),
      stepH (f2 2 2.115) (f2 2.11525 2.43249) (f2 0.3850791 0.7129518) (cls2 22 i) := by
    rw [sum_cls2 (by norm_num) (stepH (f2 2 2.115) (f2 2.11525 2.43249) (f2 0.3850791 0.7129518))]
    unfold stepH f2; norm_num [min_def]
  apply C5
  apply stepSolvable_of y (cls2 22) _ _ _ hY' hd hn
  -- `L ≤ 1` through the chords, with `T = 22 + 5K₁(2.115) − 23.9003`
  set T : ℝ := 22 + 5 * K1 2.115 - 23.9003 with hT
  have hK115 : K1 2.115 = P 0.115 := by rw [K1_P (by norm_num) (by norm_num)]; norm_num
  have hK1v0 : K1 2.11525 = P 0.11525 := by rw [K1_P (by norm_num) (by norm_num)]; norm_num
  have hK1v1 : K1 2.43249 = P 0.43249 := by rw [K1_P (by norm_num) (by norm_num)]; norm_num
  have hTpos : 0 < T := by rw [hT, hK115]; unfold P; norm_num
  have hreq0 : (2.11525 - 2) * T ≤ 0.3850791 * (K1 2 - K1 2.11525) := by
    rw [hT, hK115, hK1v0, K1_two]; unfold P; norm_num
  have hreq1 : (2.43249 - 2.115) * T ≤ 0.7129518 * (K1 2.115 - K1 2.43249) := by
    rw [hT, hK115, hK1v1]; unfold P; norm_num
  have hterm : ∀ i, (‖y i‖ - f2 2 2.115 (cls2 22 i)) / f2 0.3850791 0.7129518 (cls2 22 i) ≤
      (K1 (f2 2 2.115 (cls2 22 i)) - K1 ‖y i‖) / T := by
    intro i
    have hm := hY'.mem_lo i
    have hM := hY'.mem_hi i
    rcases cls2_cases 22 i with hr | hr <;> rw [hr] at hm hM ⊢ <;>
      simp only [f2, Fin.isValue, ↓reduceIte, one_ne_zero] at hm hM ⊢
    · exact term_le_loss (by norm_num) (by norm_num) hm hM (by norm_num) hTpos hreq0
    · exact term_le_loss (by norm_num) (by norm_num) hm hM (by norm_num) hTpos hreq1
  unfold stepL
  refine (sum_le_sum (fun i _ => hterm i)).trans ?_
  rw [← sum_div, sum_sub_distrib, sum_cls2 (by norm_num) (fun r => K1 (f2 2 2.115 r))]
  simp only [f2, Fin.isValue, ↓reduceIte, one_ne_zero, K1_two]
  rw [div_le_one hTpos, hT]
  push_cast
  linarith

/-! ### The ladder of `N = 22` -/

/-- 22 inner and `m` outer points, `m = 6, …, 9`, have `Σ K₁ < 24 − η_m` (Table 3), by Lemma
6.11. -/
theorem ladder22 (H : LemChord) (C : Check22) (CL : CheckLadder22) :
    ∀ p ∈ ([(6, 0.0622), (7, 0.0332), (8, 0.01265), (9, 0.00008)] : List (ℕ × ℝ)),
      ∀ Y, InOut 22 p.1 Y → ∑ y ∈ Y, K1 ‖y‖ < 24 - p.2 := by
  have B5 := bound22_5 C
  have R := lemma_ladders_b H CL
  have r6 := R (6, 2.485, 0.0622) (by simp [rungs22])
  have r7 := R (7, 2.500, 0.0332) (by simp [rungs22])
  have r8 := R (8, 2.517, 0.01265) (by simp [rungs22])
  have r9 := R (9, 2.535, 0.00008) (by simp [rungs22])
  have b6 := lem_removal 22 6 0.0997 0.0622 2.485 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) B5 r6
    (by rw [K1_P (by norm_num) (by norm_num)]; unfold P; norm_num)
  have b7 := lem_removal 22 7 0.0622 0.0332 2.500 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) b6 r7
    (by rw [K1_P (by norm_num) (by norm_num)]; unfold P; norm_num)
  have b8 := lem_removal 22 8 0.0332 0.01265 2.517 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) b7 r8
    (by rw [K1_P (by norm_num) (by norm_num)]; unfold P; norm_num)
  have b9 := lem_removal 22 9 0.01265 0.00008 2.535 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) b8 r9
    (by rw [K1_P (by norm_num) (by norm_num)]; unfold P; norm_num)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  exacts [b6, b7, b8, b9]

/-- The pairs `(22 + m, 22)`, `4 ≤ m ≤ 9`: `(26,22)` by `K⁽⁴⁾`, `(27,22)` by `K⁽⁵⁾`, and
`(28,22)`–`(31,22)` by the ladder, from Lemma 4.2, the three certificates of Section E.4 and the
four of Lemma E.1 (b). -/
theorem pair_22 (H : LemChord) (C : Check22) (CL : CheckLadder22) (n : ℕ)
    (hn : n - 22 ∈ [4, 5, 6, 7, 8, 9])
    (h22 : 22 ≤ n) : PairBound n 22 := by
  intro y hmono hnorm hsep hN
  obtain ⟨hio, hsum⟩ := inout_of_family y hnorm hsep hN
  rw [← hsum]
  have L := ladder22 H C CL
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with h | h | h | h | h | h <;> rw [h] at hio
  · have := bound22_4 C.1 C.2.1 _ hio; linarith
  · have := bound22_5 C _ hio; linarith
  · have := L (6, 0.0622) (by simp) _ hio; simp only at this; linarith
  · have := L (7, 0.0332) (by simp) _ hio; simp only at this; linarith
  · have := L (8, 0.01265) (by simp) _ hio; simp only at this; linarith
  · have := L (9, 0.00008) (by simp) _ hio; simp only at this; linarith

end D4Packing.CasePairs
