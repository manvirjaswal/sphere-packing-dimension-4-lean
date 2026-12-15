/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.Hyps

/-!
# The two-class closing of Section 6.1

The closing used by most pairs of Section 6: the `N` inner points in `[2, 2.11525]` as class `0`,
the `n − N` outer points in `[2.115246, 2.572730]` as class `1`, and `σ ≥ 0`; by Lemma 4.2, if the
system (𝒮) with `ū_r = min{1, A_r}` has no solution, then `Σ K₁ < 24 − σ` (`close_std_win`,
`std_close`).
-/

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

/-- The classes: the first `N` points in class `0`, the others in class `1`. -/
def cls2 {n : ℕ} (N : ℕ) : Fin n → Fin 2 := fun i => if i.val < N then 0 else 1

theorem sum_cls2 {n N : ℕ} (hN : N ≤ n) (f : Fin 2 → ℝ) :
    ∑ i : Fin n, f (cls2 N i) = N * f 0 + (n - N : ℕ) * f 1 := by
  rw [← sum_filter_add_sum_filter_not univ (fun i : Fin n => i.val < N)]
  have h1 : ∑ i ∈ univ.filter (fun i : Fin n => i.val < N), f (cls2 N i) =
      ∑ i ∈ univ.filter (fun i : Fin n => i.val < N), f 0 :=
    sum_congr rfl fun i hi => by simp only [mem_filter, mem_univ, true_and] at hi; simp [cls2, hi]
  have h2 : ∑ i ∈ univ.filter (fun i : Fin n => ¬ i.val < N), f (cls2 N i) =
      ∑ i ∈ univ.filter (fun i : Fin n => ¬ i.val < N), f 1 :=
    sum_congr rfl fun i hi => by simp only [mem_filter, mem_univ, true_and] at hi; simp [cls2, hi]
  have hc : (univ.filter (fun i : Fin n => ¬ i.val < N)).card = n - N := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
        (fun i : Fin n => i.val < N)
    rw [card_filter_val_lt hN, card_univ, Fintype.card_fin] at this; omega
  rw [h1, h2, sum_const, sum_const, card_filter_val_lt hN, hc, nsmul_eq_mul, nsmul_eq_mul]

/-- The lower window ends `a₀ = 2` and `a₁ = 2.115246`. -/
noncomputable def aStd (r : Fin 2) : ℝ := if r = 0 then 2 else 2.115246
/-- The upper window ends `v₀ = 2.11525` and `v₁ = 2.572730`. -/
noncomputable def vStd (r : Fin 2) : ℝ := if r = 0 then 2.11525 else 2.572730

theorem K1_a1 : K1 2.115246 = P 0.115246 := by rw [K1_P (by norm_num) (by norm_num)]; norm_num
theorem K1_v0 : K1 2.11525 = P 0.11525 := by rw [K1_P (by norm_num) (by norm_num)]; norm_num
theorem K1_v1 : K1 2.572730 = 0 := K1_zero (by linarith [ζ_bounds.2])

theorem K1_a1_bounds : (0.62798 : ℝ) < K1 2.115246 ∧ K1 2.115246 < 0.62799 := by
  rw [K1_a1]; unfold P; norm_num
theorem K1_v0_bounds : (0.62797 : ℝ) < K1 2.11525 ∧ K1 2.11525 < 0.62798 := by
  rw [K1_v0]; unfold P; norm_num

theorem inner_iff {n : ℕ} (y : Fin n → E4) (hmono : Monotone (fun i => ‖y i‖)) (N : ℕ)
    (hN : (univ.filter (fun i => ‖y i‖ ≤ ρ)).card = N) (i : Fin n) : ‖y i‖ ≤ ρ ↔ i.val < N := by
  rw [← hN]; exact lt_count_iff (fun i => ‖y i‖) hmono ρ i

theorem in_std_windows {n : ℕ} (y : Fin n → E4) (hmono : Monotone (fun i => ‖y i‖)) (N : ℕ)
    (hN : (univ.filter (fun i => ‖y i‖ ≤ ρ)).card = N) (hnorm : ∀ i, 2 ≤ ‖y i‖ ∧ ‖y i‖ < ζ)
        (i : Fin n) :
    aStd (cls2 N i) ≤ ‖y i‖ ∧ ‖y i‖ ≤ vStd (cls2 N i) := by
  have hi := inner_iff y hmono N hN i
  unfold cls2 aStd vStd
  by_cases h : i.val < N
  · simp only [h, if_true]
    exact ⟨(hnorm i).1, (hi.mpr h).trans ρ_lt.le⟩
  · simp only [h, ↓reduceIte, Fin.isValue, one_ne_zero]
    have : ¬ ‖y i‖ ≤ ρ := fun h' => h (hi.mp h')
    push Not at this
    exact ⟨(ρ_gt.trans this).le, ((hnorm i).2.trans ζ_lt).le⟩

/-- Lemma 4.2 as used in Section 6: points in their windows with `Σ K₁ ≥ 24 − σ`, `T > 0`, mark
bounds `min{1, A_r} ≤ ū_r ≤ 1` and `Σ_i ū_{r_i} ≥ 1` solve the system of Lemma 4.2. -/
theorem chordSolvable_of (H : LemChord) {n : ℕ} (y : Fin n → E4) {κ : Type} (cls : Fin n → κ)
    (a v h : κ → ℝ) (σ : ℝ)
    (hnorm : ∀ i, 2 ≤ ‖y i‖) (hsep : Sep 2 y)
    (hwin : ∀ i, a (cls i) ≤ ‖y i‖ ∧ ‖y i‖ ≤ v (cls i))
    (hwin2 : ∀ i, 2 ≤ a (cls i) ∧ v (cls i) ≤ 2.64)
    (hK : ∀ i, K1 (v (cls i)) < K1 (a (cls i)) ∨ a (cls i) = v (cls i))
    (hσ : 0 ≤ σ) (hT : 0 < chordT cls a σ)
    (hh : ∀ i, min 1 (chordA a v (chordT cls a σ) (cls i)) ≤ h (cls i) ∧ h (cls i) ≤ 1)
    (hsum : 24 - σ ≤ ∑ i, K1 ‖y i‖) (hnh : 1 ≤ ∑ i, h (cls i)) :
    ChordSolvable cls a v h σ := by
  obtain ⟨u, hu, hu1, -, hcap⟩ := H κ n y cls a v h σ hnorm hsep hwin hwin2 hK hσ hT hh hsum hnh
  refine ⟨fun i => dir (y i), fun i => norm_dir ?_, u, ⟨hu, hu1⟩, hcap⟩
  intro h0; have := (hnorm i); rw [h0, norm_zero] at this; norm_num at this

/-- `T = N + m K₁(2.115246) − 24 + σ` of Lemma 4.2 for the two classes. -/
noncomputable def Tstd (N m : ℕ) (σ : ℝ) : ℝ := N + m * K1 2.115246 - 24 + σ

/-- The mark bounds `ū_r = min{1, A_r}` for the two classes. -/
noncomputable def hStd (N m : ℕ) (σ : ℝ) (r : Fin 2) : ℝ := min 1 (chordA aStd vStd (Tstd N m σ) r)

theorem chordT_std {n N : ℕ} (hN : N ≤ n) (σ : ℝ) :
    chordT (cls2 (n := n) N) aStd σ = Tstd N (n - N) σ := by
  unfold chordT Tstd
  rw [sum_cls2 hN (fun r => K1 (aStd r))]
  simp [aStd, K1_two]

/-- The two-class closing: for `n` points as in Section 6 with the first `N` inner, `1 ≤ N < n` and
`T = N + (n − N)K₁(2.115246) − 24 + σ > 0`, if the system (𝒮) of Lemma 4.2 with these classes, `σ`
and `ū_r = min{1, A_r}` has no solution, then `Σ K₁ < 24 − σ`. -/
theorem close_std_win (H : LemChord) {n : ℕ} (N : ℕ) (hN1 : 1 ≤ N) (hNn : N < n) (σ : ℝ)
    (hσ : 0 ≤ σ)
    (hσ1 : σ ≤ 1)
    (hT : 0 < Tstd N (n - N) σ)
    (y : Fin n → E4) (hnorm : ∀ i, 2 ≤ ‖y i‖) (hsep : Sep 2 y)
    (hwin : ∀ i, aStd (cls2 N i) ≤ ‖y i‖ ∧ ‖y i‖ ≤ vStd (cls2 N i)) (hNle : N ≤ 32)
    (hcheck : ¬ ChordSolvable (cls2 (n := n) N) aStd vStd (hStd N (n - N) σ) σ) :
    ∑ i, K1 ‖y i‖ < 24 - σ := by
  by_contra hcon
  push Not at hcon
  apply hcheck
  have hTe := chordT_std (n := n) hNn.le σ
  have hK1a := K1_a1_bounds
  have hK1v := K1_v0_bounds
  refine chordSolvable_of H y (cls2 N) aStd vStd (hStd N (n - N) σ) σ hnorm hsep
    hwin ?_ ?_ hσ (by rw [hTe]; exact hT) ?_ hcon ?_
  · intro i; unfold aStd vStd; split <;> norm_num
  · intro i; unfold aStd vStd; split
    · left; rw [K1_two]; linarith
    · left; rw [K1_v1]; linarith
  · intro i; rw [hTe]; exact ⟨le_rfl, min_le_left _ _⟩
  -- `Σ_r n_r min{1, A_r} ≥ 1`, since `N A₀ + m A₁ ≥ 1` (that is `N K₁(2.11525) ≤ 24`) and both
  -- classes occur
  ·
    rw [sum_cls2 hNn.le (hStd N (n - N) σ)]
    unfold hStd chordA
    simp only [aStd, vStd, K1_two, K1_v1, sub_zero, Fin.isValue, ↓reduceIte, one_ne_zero]
    set T := Tstd N (n - N) σ
    have hm1 : (1 : ℝ) ≤ ((n - N : ℕ) : ℝ) := by
      have : 1 ≤ n - N := by omega
      exact_mod_cast this
    have hN1' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hNle' : (N : ℝ) ≤ 32 := by exact_mod_cast hNle
    have hA0 : 0 ≤ (1 - K1 2.11525) / T := div_nonneg (by linarith) hT.le
    have hA1 : 0 ≤ K1 2.115246 / T := div_nonneg (by linarith) hT.le
    have hsumA : 1 ≤ N * ((1 - K1 2.11525) / T) + ((n - N : ℕ) : ℝ) * (K1 2.115246 / T) := by
      rw [show (N : ℝ) * ((1 - K1 2.11525) / T) + ((n - N : ℕ) : ℝ) * (K1 2.115246 / T) =
        (N * (1 - K1 2.11525) + ((n - N : ℕ) : ℝ) * K1 2.115246) / T by field_simp]
      rw [le_div_iff₀ hT]
      simp only [T, Tstd]; nlinarith
    rcases le_total 1 ((1 - K1 2.11525) / T) with h0 | h0
    · rw [min_eq_left h0]
      have := min_le_right (1 : ℝ) (K1 2.115246 / T)
      have : 0 ≤ min (1 : ℝ) (K1 2.115246 / T) := le_min zero_le_one hA1
      nlinarith
    · rw [min_eq_right h0]
      rcases le_total 1 (K1 2.115246 / T) with h1 | h1
      · rw [min_eq_left h1]; nlinarith
      · rw [min_eq_right h1]; linarith

theorem std_close (H : LemChord) {n : ℕ} (N : ℕ) (hN1 : 1 ≤ N) (hNn : N < n) (σ : ℝ) (hσ : 0 ≤ σ)
    (hσ1 : σ ≤ 1) (hT : 0 < Tstd N (n - N) σ)
    (y : Fin n → E4) (hmono : Monotone (fun i => ‖y i‖)) (hnorm : ∀ i, 2 ≤ ‖y i‖ ∧ ‖y i‖ < ζ)
    (hsep : Sep 2 y) (hN : (univ.filter (fun i => ‖y i‖ ≤ ρ)).card = N) (hNle : N ≤ 32)
    (hcheck : ¬ ChordSolvable (cls2 (n := n) N) aStd vStd (hStd N (n - N) σ) σ) :
    ∑ i, K1 ‖y i‖ < 24 - σ :=
  close_std_win H N hN1 hNn σ hσ hσ1 hT y (fun i => (hnorm i).1) hsep
      (in_std_windows y hmono N hN hnorm) hNle
    hcheck

theorem cls2_cases {n : ℕ} (N : ℕ) (i : Fin n) : cls2 N i = 0 ∨ cls2 N i = 1 := by
  unfold cls2; split <;> simp

end D4Packing.CasePairs
