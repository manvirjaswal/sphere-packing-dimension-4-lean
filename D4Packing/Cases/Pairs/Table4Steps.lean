/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.Table4Vertex
import D4Packing.Cases.Pairs.StepsClose

/-!
# Rows 1–10 of Table 4: marks from fixed steps

The first ten slices of `(26,24)`: row 1 through Lemma 6.3 and Lemma 6.4 (`slice_first`); rows 2–10
through Lemma E.2 (c) (ii) and (b), where the certificate gives `L_ℓ > 1`, and Lemma 6.4 for the
summands of `L_ℓ` (`slice_floor2624`).
-/

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

theorem sum_erase25 (f : Fin 26 → ℝ) :
    ∑ i ∈ univ.erase i25, f i = ∑ j : Fin 24, f j.castSucc.castSucc + f i24 := by
  have h := add_sum_erase univ f (mem_univ i25)
  rw [sum26] at h; linarith

/-- Rows 2–10 of Table 4: for a weight `Γ` convex, nonincreasing and continuous with `Γ(2) = 1`,
`σ = 0`, steps `d_r` of `dSl`, floor `ℓ` on the larger outer mark (`ℓ₀ = 0`), the certificate of the
slice and the vertex check `VB`, inner norms in `[2, 2.11525]`, outer norms in `[2.115246, q₁]` and
larger outer norm at least `q₀` give `Σ Γ < 24 − η`. -/
theorem slice_floor2624 (Γ : ℝ → ℝ) (hΓc : ConvexOn ℝ (Set.Icc 2 2.64) Γ)
    (hΓa : AntitoneOn Γ (Set.Icc 2 2.64))
    (hcont : Continuous Γ) (q0 q1 ℓ η d0 d1 : ℝ) (hq1 : 2.11525 ≤ q1) (hq1' : q1 ≤ 2.64)
        (hq0 : 2 ≤ q0)
    (hd0e : dSl Γ 0 q1 0 = d0) (hd1e : dSl Γ 0 q1 1 = d1) (hd0 : 0 < d0) (hd1 : 0 < d1)
    (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (hlo1 : 0.000246 / d1 < (q1 - 2.115) / d1)
        (hlk1 : ℓ < (q1 - 2.115) / d1)
    (hll : 0.000246 / d1 + ℓ ≤ 1) (hq0ℓ : q0 ≤ 2.115 + d1 * ℓ)
    (C : BentCert aSl (vSl q1) (dSl Γ 0 q1) 0 ℓ)
    (V : VB Γ d0 d1 (0.11525 / d0) ((q1 - 2.115) / d1) (0.000246 / d1) ℓ (Γ q0) η)
    (y : Fin 26 → E4) (hsep : Sep 2 y)
        (hin : ∀ i : Fin 26, i.val < 24 → 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.11525)
    (hout : ∀ i : Fin 26, 24 ≤ i.val → 2.115246 ≤ ‖y i‖ ∧ ‖y i‖ ≤ q1) (hq : q0 ≤ ‖y i25‖) :
    ∑ i, Γ ‖y i‖ < 24 - η := by
  have hY := classes26 y hsep q1 hq1 hq1' hin
      (fun i hi => ⟨by linarith [(hout i hi).1], (hout i hi).2⟩)
  have hd : ∀ r, 0 < dSl Γ 0 q1 r := fun r => by
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with h | h <;> subst h
    · rw [hd0e]; exact hd0
    · rw [hd1e]; exact hd1
  have e0 : ∀ i : Fin 26, i.val < 24 → (‖y i‖ - aSl (cls26 i)) / dSl Γ 0 q1 (cls26 i) =
      (‖y i‖ - 2) / d0 :=
    fun i hi => by rw [cls26_lt hi, hd0e]; simp [aSl, f2]
  have e1 : ∀ i : Fin 26, 24 ≤ i.val → (‖y i‖ - aSl (cls26 i)) / dSl Γ 0 q1 (cls26 i) =
      (‖y i‖ - 2.115) / d1 :=
    fun i hi => by rw [cls26_ge hi, hd1e]; simp [aSl, f2]
  -- the certificate gives `L_ℓ > 1`
  have hLℓ : 1 < max ℓ ((‖y i25‖ - aSl (cls26 i25)) / dSl Γ 0 q1 (cls26 i25)) +
      ∑ i ∈ univ.erase i25, (‖y i‖ - aSl (cls26 i)) / dSl Γ 0 q1 (cls26 i) := by
    by_contra hL
    push Not at hL
    have cii := fun (h : Fin 2 → ℝ) (hh : ∀ r, min 1 ((vSl q1 r - aSl r) / dSl Γ 0 q1 r) ≤ h r)
        (hℓh : ℓ ≤ h (cls26 i25)) =>
      lem_bent_c_ii y cls26 aSl (vSl q1) (dSl Γ 0 q1) h hY hd hh i25 ℓ hℓ0 hℓh hL
    obtain ⟨⟨hU1, hU2⟩, hU3⟩ := cii (fun _ => 1) (fun r => min_le_left _ _) hℓ1
    refine bent_excl C y hY _ (fun i => ?_) (fun h hcap hℓ i => ?_) hU2 ?_ ?_
    · exact (hU1 i).1
    · exact ((cii h hcap (by rw [cls26_25]; exact hℓ)).1.1 i).2
    · have h24 := (hU1 i24).1
      have h25 := (hU1 i25).1
      have p24 : 0 ≤ (‖y i24‖ - aSl (cls26 i24)) / dSl Γ 0 q1 (cls26 i24) :=
        div_nonneg (by linarith [hY.mem_lo i24]) (hd _).le
      have p25 : 0 ≤ (‖y i25‖ - aSl (cls26 i25)) / dSl Γ 0 q1 (cls26 i25) :=
        div_nonneg (by linarith [hY.mem_lo i25]) (hd _).le
      exact le_min (le_trans p24 h24) (le_trans p25 h25)
    · simp only [ite_true] at hU3
      refine le_trans ?_ (le_max_right _ _)
      simp only [ite_true]; exact hU3
  -- Lemma 6.4 for the summands of `L_ℓ`
  rw [sum_erase25, e1 i25 (by simp [i25]), e1 i24 (by simp [i24])] at hLℓ
  rw [sum_congr rfl (fun j _ => e0 _ (cc_lt j))] at hLℓ
  have hmono : ∀ {s t : ℝ}, s ∈ Set.Icc (2:ℝ) 2.64 → t ∈ Set.Icc (2:ℝ) 2.64 → s ≤ t → Γ t ≤ Γ s :=
    fun hs ht hst => hΓa hs ht hst
  have h25 := hout i25 (by simp [i25])
  have h24 := hout i24 (by simp [i24])
  refine vertex_bound Γ hΓc hΓa hcont d0 d1 (0.000246 / d1) ℓ (Γ q0) q1 η hd0 hd1 hq1'
    (div_nonneg (by norm_num) hd1.le) hlo1 hℓ0 hlk1 hll ?_ V (fun i => ‖y i‖)
    (fun j => hin _ (cc_lt j)) ⟨?_, h24.2⟩ ⟨by linarith [h25.1], h25.2⟩ ?_ (by linarith)
  · have hc1 : d1 * ((q1 - 2.115) / d1) = q1 - 2.115 := by field_simp
    have : d1 * ℓ ≤ q1 - 2.115 := by rw [← hc1]; exact mul_le_mul_of_nonneg_left hlk1.le hd1.le
    exact hmono ⟨hq0, by linarith⟩ ⟨by nlinarith, by linarith⟩ hq0ℓ
  · rw [mul_div_cancel₀ _ hd1.ne']; linarith [h24.1]
  · intro _
    exact hmono ⟨hq0, by linarith⟩ ⟨by linarith [h25.1], by linarith [h25.2]⟩ hq

/-- Row 1 of Table 4 (`q ≤ 2.25`, no floor): the certificate of Lemma 6.3 and Lemma 6.4, with both
outer entries at least `0.000246/d₁`, give `Σ Γ < 24 − η`. -/
theorem slice_first (Γ : ℝ → ℝ) (hΓc : ConvexOn ℝ (Set.Icc 2 2.64) Γ)
    (hΓa : AntitoneOn Γ (Set.Icc 2 2.64))
    (hcont : Continuous Γ) (q1 η d0 d1 : ℝ) (hq1 : 2.11525 ≤ q1) (hq1' : q1 ≤ 2.64)
    (hd0e : dSl Γ 0 q1 0 = d0) (hd1e : dSl Γ 0 q1 1 = d1) (hd0 : 0 < d0) (hd1 : 0 < d1)
    (hlo1 : 0.000246 / d1 < (q1 - 2.115) / d1) (hll : 0.000246 / d1 + 0.000246 / d1 ≤ 1)
    (hn : 1 ≤ 24 * min 1 ((2.11525 - 2) / d0) + 2 * min 1 ((q1 - 2.115) / d1))
    (C : StepCert cls26 aSl (vSl q1) (dSl Γ 0 q1))
    (V : VB Γ d0 d1 (0.11525 / d0) ((q1 - 2.115) / d1) (0.000246 / d1) (0.000246 / d1)
      (Γ (2.115 + d1 * (0.000246 / d1))) η)
    (y : Fin 26 → E4) (hsep : Sep 2 y)
        (hin : ∀ i : Fin 26, i.val < 24 → 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.11525)
    (hout : ∀ i : Fin 26, 24 ≤ i.val → 2.115246 ≤ ‖y i‖ ∧ ‖y i‖ ≤ q1) :
    ∑ i, Γ ‖y i‖ < 24 - η := by
  have hY := classes26 y hsep q1 hq1 hq1' hin
      (fun i hi => ⟨by linarith [(hout i hi).1], (hout i hi).2⟩)
  have hd : ∀ r, 0 < dSl Γ 0 q1 r := fun r => by
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with h | h <;> subst h
    · rw [hd0e]; exact hd0
    · rw [hd1e]; exact hd1
  have hn' : 1 ≤ ∑ i, stepH aSl (vSl q1) (dSl Γ 0 q1) (cls26 i) := by
    rw [sum_cls2 (by norm_num) (stepH aSl (vSl q1) (dSl Γ 0 q1))]
    simp only [stepH, aSl, vSl, f2, ↓reduceIte, Fin.isValue, one_ne_zero, hd0e, hd1e]
    push_cast; linarith
  have hL := steps_close y cls26 aSl (vSl q1) (dSl Γ 0 q1) hY hd hn' (not_step_of_cert C)
  unfold stepL at hL
  rw [sum26] at hL
  have e0 : ∀ i : Fin 26, i.val < 24 → (‖y i‖ - aSl (cls26 i)) / dSl Γ 0 q1 (cls26 i) =
      (‖y i‖ - 2) / d0 :=
    fun i hi => by rw [cls26_lt hi, hd0e]; simp [aSl, f2]
  have e1 : ∀ i : Fin 26, 24 ≤ i.val → (‖y i‖ - aSl (cls26 i)) / dSl Γ 0 q1 (cls26 i) =
      (‖y i‖ - 2.115) / d1 :=
    fun i hi => by rw [cls26_ge hi, hd1e]; simp [aSl, f2]
  rw [e1 i25 (by simp [i25]), e1 i24 (by simp [i24]),
      sum_congr rfl (fun j _ => e0 _ (cc_lt j))] at hL
  have h25 := hout i25 (by simp [i25])
  have h24 := hout i24 (by simp [i24])
  have hmono : ∀ {s t : ℝ}, s ∈ Set.Icc (2:ℝ) 2.64 → t ∈ Set.Icc (2:ℝ) 2.64 → s ≤ t → Γ t ≤ Γ s :=
    fun hs ht hst => hΓa hs ht hst
  have e246 : 2.115 + d1 * (0.000246 / d1) = 2.115246 := by rw [mul_div_cancel₀ _ hd1.ne']; norm_num
  refine vertex_bound Γ hΓc hΓa hcont d0 d1 (0.000246 / d1) (0.000246 / d1) _ q1 η hd0 hd1 hq1'
    (div_nonneg (by norm_num) hd1.le) hlo1 (div_nonneg (by norm_num) hd1.le) hlo1 hll le_rfl V
        (fun i => ‖y i‖)
    (fun j => hin _ (cc_lt j)) ⟨by rw [e246]; exact h24.1, h24.2⟩ ⟨by linarith [h25.1], h25.2⟩ ?_ ?_
  · intro _; rw [e246]
    exact hmono ⟨by norm_num, by norm_num⟩ ⟨by linarith [h25.1], by linarith [h25.2]⟩ h25.1
  · linarith [le_max_right (0.000246 / d1) ((‖y i25‖ - 2.115) / d1)]

end D4Packing.CasePairs
