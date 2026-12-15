/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Counts.Table
import D4Packing.Cases.Pairs.K1Floors

/-!
# Theorem 3.1

Let `Y` be a set of `n` points of `ℝ⁴`, `25 ≤ n ≤ 32`, with norms in `[2, ζ)`, mutual distances at
least `2` and `Σ K₁(|y|) ≥ 24`. Then `(n, N)`, with `N` the number of inner points, is one of 51
pairs. The proof is the paper's (Section 3.5), from Proposition 3.5 through Lemma 3.6, and
Proposition 3.7.
-/

namespace D4Packing.PackingBounds

open Real Finset D4Packing.CasePairs

/-- A sum over `Fin n` split at `k`, bounded termwise. -/
theorem table_split_le {n : ℕ} (f : Fin n → ℝ) (k : ℕ) (hk : k ≤ n) (A B : ℝ)
    (hA : ∀ i : Fin n, i.val < k → f i ≤ A) (hB : ∀ i : Fin n, ¬ i.val < k → f i ≤ B) :
    ∑ i, f i ≤ k * A + (n - k : ℕ) * B := by
  rw [← sum_filter_add_sum_filter_not univ (fun i : Fin n => i.val < k)]
  have hc : (univ.filter (fun i : Fin n => ¬ i.val < k)).card = n - k := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun i : Fin n => i.val < k)
    rw [card_filter_val_lt hk, card_univ, Fintype.card_fin] at this; omega
  have h1 := sum_le_sum (fun i hi => hA i (by simpa using hi) :
    ∀ i ∈ univ.filter (fun i : Fin n => i.val < k), f i ≤ A)
  have h2 := sum_le_sum (fun i hi => hB i (by simpa using hi) :
    ∀ i ∈ univ.filter (fun i : Fin n => ¬ i.val < k), f i ≤ B)
  rw [sum_const, card_filter_val_lt hk, nsmul_eq_mul] at h1
  rw [sum_const, hc, nsmul_eq_mul] at h2
  linarith

/-- In a family listed by nondecreasing norm, a point of rank above the number of inner points is
outer, so its weight is at most `κ₁ = K₁(2.115246)`. -/
theorem K1_outer {n : ℕ} (y : Fin n → E4) (hm : Monotone (fun i => ‖y i‖)) (i : Fin n)
    (hi : (univ.filter (fun j => ‖y j‖ ≤ ρ)).card ≤ i.val) : K1 ‖y i‖ ≤ K1 2.115246 := by
  have hout : ¬ ‖y i‖ ≤ ρ := fun h => by
    have h' : i.val < (univ.filter (fun j => ‖y j‖ ≤ ρ)).card :=
      (lt_count_iff (fun j => ‖y j‖) hm ρ i).mp h
    omega
  push Not at hout
  exact K1_anti (by norm_num) (by linarith [ρ_gt])

set_option maxHeartbeats 4000000 in
/-- **Theorem 3.1.** Let `Y` be a set of `n` points of `ℝ⁴`, `25 ≤ n ≤ 32`, with norms
`s₁ ≤ … ≤ s_n` in `[2, ζ)`, mutual distances at least `2` and `Σ_{y∈Y} K₁(|y|) ≥ 24`, and let `N` be
the number of inner points. Then `(n, N)` is one of the 51 pairs of `inTable`. (Here `Y` is a family
listed by nondecreasing norm; the hypotheses are Propositions 3.5 and 3.7.) -/
theorem thm_table (hnear : PropNear) (hmixed : PropMixed) {n : ℕ} (y : Fin n → E4)
    (hm : Monotone (fun i => ‖y i‖)) (hr : ∀ i, 2 ≤ ‖y i‖ ∧ ‖y i‖ < ζ) (hs : Sep 2 y)
    (hsum : 24 ≤ ∑ i, K1 ‖y i‖) (hn1 : 25 ≤ n) (hn : n ≤ 32) :
    inTable n (univ.filter (fun i => ‖y i‖ ≤ ρ)).card := by
  have hζ := ζ_lt
  -- the half-scaled points, with half-norms in `[1, 1.32]`, mutual distances at least `1` and
  -- `Σ g ≥ 24`
  obtain ⟨z, hzdef⟩ : ∃ z : Fin n → E4, z = fun i => (1 / 2 : ℝ) • y i := ⟨_, rfl⟩
  have hz : ∀ i, ‖z i‖ = ‖y i‖ / 2 := fun i => by rw [hzdef]; exact norm_half (y i)
  have hzm : Monotone (fun i => ‖z i‖) := fun i j h => by simp only [hz]; linarith [hm h]
  have hz1 : ∀ i, 1 ≤ ‖z i‖ := fun i => by rw [hz]; linarith [(hr i).1]
  have hz2 : ∀ i, ‖z i‖ ≤ 1.32 := fun i => by rw [hz]; linarith [(hr i).2]
  have hzs : Sep 1 z := by rw [hzdef]; exact half_sep y hs
  have hG : 24 ≤ ∑ i, g ‖z i‖ := by
    have e : ∑ i, g ‖z i‖ = ∑ i, G ‖y i‖ := by
      apply sum_congr rfl; intro i _; simp only [g, hz]; ring_nf
    rw [e]
    exact hsum.trans (sum_le_sum fun i _ => K1_le_G (hr i).1)
  have hinner : (univ.filter (fun i => ‖z i‖ ≤ r_w)) = univ.filter (fun i => ‖y i‖ ≤ ρ) := by
    ext i; simp only [mem_filter, mem_univ, true_and, hz, ρ_eq]
    constructor <;> intro h <;> linarith
  obtain ⟨N, hN⟩ : ∃ N, (univ.filter (fun i => ‖y i‖ ≤ ρ)).card = N := ⟨_, rfl⟩
  rw [hN]
  have hNn : N ≤ n := by
    rw [← hN]
    calc _ ≤ (univ : Finset (Fin n)).card := card_le_card (filter_subset _ _)
      _ = n := by simp
  have hout : ∀ i : Fin n, N ≤ i.val → K1 ‖y i‖ ≤ K1 2.115246 := fun i hi =>
    K1_outer y hm i (by omega)
  have hle1 : ∀ i : Fin n, K1 ‖y i‖ ≤ 1 := fun i => K1_le_one (hr i).1
  -- a point beyond `ρ` bounds the number of inner points
  have hNle : ∀ k (hk : k < n), ρ < ‖y ⟨k, hk⟩‖ → N ≤ k := fun k hk h => by
    have h' : ¬ k < (univ.filter (fun i => ‖y i‖ ≤ ρ)).card :=
      (lt_count_iff (fun i => ‖y i‖) hm ρ ⟨k, hk⟩).not.mp (not_le.mpr h)
    omega
  -- Proposition 3.7 (b): more inner points than `n₀`
  have hmix : ∀ a : ℕ, (n, a, (1.32 : ℝ)) ∈
      ([(28, 19, 1.32), (29, 19, 1.32), (30, 20, 1.32), (31, 20, 1.32), (32, 21, 1.32)] :
        List (ℕ × ℕ × ℝ)) → a < N := fun a hrow => by
    by_contra hc; push Not at hc
    exact mixed_b z hmixed hz1 hzs hG a 1.32 hrow hz2 (by rw [hinner, hN]; exact hc)
  -- Lemma 3.6: for `n ≥ 28` the 28th norm exceeds `2.220 > ρ`
  have h28 : 28 ≤ n → N ≤ 27 := fun h => by
    have L := lem_K1floors y hnear h hn hm (fun i => (hr i).1) hs (by linarith)
    have h28' : 2 + Rf 28 < ‖y ⟨27, by omega⟩‖ := L 28 (by norm_num) h
    have e : (2 : ℝ) + Rf 28 = 2.22 := by norm_num [Rf]
    rw [e] at h28'
    exact hNle 27 (by omega) (by linarith [ρ_lt])
  unfold inTable
  interval_cases n
  · -- n = 25: with at most 22 inner points, `Σ K₁ ≤ 22 + 3κ₁ < 24`
    have hlo : 23 ≤ N := by
      by_contra hc; push Not at hc
      have := table_split_le (fun i => K1 ‖y i‖) 22 (by norm_num) 1 (K1 2.115246)
        (fun i _ => hle1 i) (fun i hi => hout i (by omega))
      have hk : 22 + 3 * K1 2.115246 < 24 := by
        simp (disch := norm_num) only [K1_P]; unfold P; norm_num
      norm_num at this; linarith
    omega
  · -- n = 26: Proposition 3.7 (a) gives `s₂₆ > 2.140`; at most 20 inner points give
    -- `Σ K₁ ≤ 20 + 6κ₁ < 24`
    have f26 : (1.070 : ℝ) < ‖z ⟨25, by norm_num⟩‖ :=
      last_step_a z hmixed hzm hz1 hzs hG 1.070 (by simp) (by norm_num)
    rw [hz] at f26
    have hhi : N ≤ 25 := hNle 25 (by norm_num) (by linarith [ρ_lt])
    have hlo : 21 ≤ N := by
      by_contra hc; push Not at hc
      have := table_split_le (fun i => K1 ‖y i‖) 20 (by norm_num) 1 (K1 2.115246)
        (fun i _ => hle1 i) (fun i hi => hout i (by omega))
      have hk : 20 + 6 * K1 2.115246 < 24 := by
        simp (disch := norm_num) only [K1_P]; unfold P; norm_num
      norm_num at this; linarith
    omega
  · -- n = 27: Proposition 3.7 (a) gives `s₂₇ > 2.200`; at most 19 inner points give
    -- `Σ K₁ ≤ 19 + 7κ₁ + K₁(2.200) < 24`
    have f27 : (1.100 : ℝ) < ‖z ⟨26, by norm_num⟩‖ :=
      last_step_a z hmixed hzm hz1 hzs hG 1.100 (by simp) (by norm_num)
    rw [hz] at f27
    have hhi : N ≤ 26 := hNle 26 (by norm_num) (by linarith [ρ_lt])
    have hlo : 20 ≤ N := by
      by_contra hc; push Not at hc
      have hlast : K1 ‖y (Fin.last 26)‖ ≤ K1 2.2 := by
        have e : ‖y (Fin.last 26)‖ = ‖y ⟨26, by norm_num⟩‖ := rfl
        exact K1_anti (by norm_num) (by rw [e]; linarith)
      have hsplit := Fin.sum_univ_castSucc (fun i => K1 ‖y i‖)
      have := table_split_le (fun i : Fin 26 => K1 ‖y i.castSucc‖) 19 (by norm_num) 1 (K1 2.115246)
        (fun i _ => hle1 _) (fun i hi => hout _ (by simp only [Fin.val_castSucc]; omega))
      have hk : 19 + 7 * K1 2.115246 + K1 2.2 < 24 := by
        simp (disch := norm_num) only [K1_P]; unfold P; norm_num
      norm_num at this; linarith
    omega
  · -- n = 28 … 32: Lemma 3.6 and Proposition 3.7 (b)
    have := hmix 19 (by simp); have := h28 (by norm_num); omega
  · have := hmix 19 (by simp); have := h28 (by norm_num); omega
  · have := hmix 20 (by simp); have := h28 (by norm_num); omega
  · have := hmix 20 (by simp); have := h28 (by norm_num); omega
  · have := hmix 21 (by simp); have := h28 (by norm_num); omega

end D4Packing.PackingBounds
