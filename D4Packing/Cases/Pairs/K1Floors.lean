/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.K1FloorsBern

/-!
# Lemma 3.6: floors on the largest norms

Lemma 3.6 (`lem_K1floors`) from Proposition 3.5 (`PropNear`), by a downward induction on the rank
`j` (`k1floors_step`), with the closing numbers of its proof (`closing_numbers`).
-/

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset

/-- The numbers `(R₂₈, …, R₃₂) = (0.220, 0.320, 0.400, 0.470, 0.530)` of Lemma 3.6, and `0`
elsewhere. -/
noncomputable def Rf : ℕ → ℝ
  | 28 => 11 / 50
  | 29 => 8 / 25
  | 30 => 2 / 5
  | 31 => 47 / 100
  | 32 => 53 / 100
  | _ => 0

theorem Rf_nonneg (k : ℕ) : 0 ≤ Rf k := by
  unfold Rf; split <;> norm_num

theorem Rf_le (k : ℕ) : Rf k ≤ 53 / 100 := by
  unfold Rf; split <;> norm_num

/-- The row `(j, R)` of Proposition 3.5 used at rank `j`, with `R ≥ 1 + R_j/2`. -/
theorem near_row (j : ℕ) (h1 : 28 ≤ j) (h2 : j ≤ 32) :
    ∃ R : ℝ, (j, R) ∈ nearRows ∧ 1 + Rf j / 2 ≤ R := by
  interval_cases j
  · exact ⟨1.110, by simp [nearRows], by norm_num [Rf]⟩
  · exact ⟨1.160, by simp [nearRows], by norm_num [Rf]⟩
  · exact ⟨1.200, by simp [nearRows], by norm_num [Rf]⟩
  · exact ⟨1.235, by simp [nearRows], by norm_num [Rf]⟩
  · exact ⟨1.265, by simp [nearRows], by norm_num [Rf]⟩

/-- On `[2, 2 + R_j]`, `K₁ ≤ (1 + q_u)G − q_u` with `u = R_j`, that is `G − K₁ ≥ q_u (1 − G)`, and
`q_u ≥ 0`. -/
theorem K1_le_q (j : ℕ) (h1 : 28 ≤ j) (h2 : j ≤ 32) :
    0 ≤ qu (Rf j) ∧ ∀ s, 2 ≤ s → s ≤ 2 + Rf j → K1 s ≤ (1 + qu (Rf j)) * G s - qu (Rf j) := by
  have hG : ∀ s, 2 ≤ s → s ≤ 2.53 → G s = (1 - 25 / 16 * (s - 2)) ^ 2 := by
    intro s _ hs; rw [G_eq (by linarith)]; ring
  interval_cases j
  · refine ⟨by rw [show Rf 28 = 11/50 from rfl, q28_eq]; norm_num, fun s hs hs' => ?_⟩
    rw [show Rf 28 = 11/50 from rfl] at hs' ⊢;
        rw [q28_eq, K1_P hs (by linarith), hG s hs (by linarith)]
    exact bern28 (s - 2) (by linarith) (by linarith)
  · refine ⟨by rw [show Rf 29 = 8/25 from rfl, q29_eq]; norm_num, fun s hs hs' => ?_⟩
    rw [show Rf 29 = 8/25 from rfl] at hs' ⊢;
        rw [q29_eq, K1_P hs (by linarith), hG s hs (by linarith)]
    exact bern29 (s - 2) (by linarith) (by linarith)
  · refine ⟨by rw [show Rf 30 = 2/5 from rfl, q30_eq]; norm_num, fun s hs hs' => ?_⟩
    rw [show Rf 30 = 2/5 from rfl] at hs' ⊢;
        rw [q30_eq, K1_P hs (by linarith), hG s hs (by linarith)]
    exact bern30 (s - 2) (by linarith) (by linarith)
  · refine ⟨by rw [show Rf 31 = 47/100 from rfl, q31_eq]; norm_num, fun s hs hs' => ?_⟩
    rw [show Rf 31 = 47/100 from rfl] at hs' ⊢;
        rw [q31_eq, K1_P hs (by linarith), hG s hs (by linarith)]
    exact bern31 (s - 2) (by linarith) (by linarith)
  · refine ⟨by rw [show Rf 32 = 53/100 from rfl, q32_eq]; norm_num, fun s hs hs' => ?_⟩
    rw [show Rf 32 = 53/100 from rfl] at hs' ⊢;
        rw [q32_eq, K1_P hs (by linarith), hG s hs (by linarith)]
    exact bern32 (s - 2) (by linarith) (by linarith)

theorem K1R (k : ℕ) : K1 (2 + Rf k) = P (Rf k) := by
  rw [K1_P (by linarith [Rf_nonneg k]) (by linarith [Rf_le k])]; ring_nf

/-- The closing numbers of the proof of Lemma 3.6:
`(j − 24) q_{R_j} − Σ_{j<k≤32} K₁(2 + R_k) > 0.0203` (the sum is written over `k ∈ [j, 32)` with
`R_{k+1}`). -/
theorem closing_numbers (j : ℕ) (h1 : 28 ≤ j) (h2 : j ≤ 32) :
    0.0203 < ((j : ℝ) - 24) * qu (Rf j) - ∑ k ∈ Ico j 32, K1 (2 + Rf (k + 1)) := by
  interval_cases j
  · rw [show Rf 28 = 11/50 from rfl, q28_eq]
    simp only [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero, K1R]
    norm_num [Rf, P]
  · rw [show Rf 29 = 8/25 from rfl, q29_eq]
    simp only [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero, K1R]
    norm_num [Rf, P]
  · rw [show Rf 30 = 2/5 from rfl, q30_eq]
    simp only [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero, K1R]
    norm_num [Rf, P]
  · rw [show Rf 31 = 47/100 from rfl, q31_eq]
    simp only [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero, K1R]
    norm_num [Rf, P]
  · rw [show Rf 32 = 53/100 from rfl, q32_eq]
    simp only [Finset.Ico_self, Finset.sum_empty]
    norm_num

section Main

variable {n : ℕ} (y : Fin n → E4)

theorem half_sep (hs : Sep 2 y) : Sep 1 (fun i => (1 / 2 : ℝ) • y i) := by
  intro i j hij
  have := hs i j hij
  rw [dist_eq_norm] at this ⊢
  rw [← smul_sub, norm_smul]; norm_num; linarith

theorem norm_half (v : E4) : ‖(1 / 2 : ℝ) • v‖ = ‖v‖ / 2 := by
  rw [norm_smul]; norm_num; ring

/-- The step of the downward induction: if `s_j ≤ 2 + R_j` and `s_k > 2 + R_k` for `j < k ≤ n`, then
`Σ K₁ ≤ 24 − 0.0203`. -/
theorem k1floors_step (H : PropNear) (hn : n ≤ 32) (hmono : Monotone (fun i => ‖y i‖))
    (hnorm : ∀ i, 2 ≤ ‖y i‖)
    (hsep : Sep 2 y) (j : ℕ) (hj1 : 28 ≤ j) (hjn : j ≤ n) (hle : ‖y ⟨j - 1, by omega⟩‖ ≤ 2 + Rf j)
    (hup : ∀ k (hk1 : j < k) (hk2 : k ≤ n), 2 + Rf k < ‖y ⟨k - 1, by omega⟩‖) :
    ∑ i, K1 ‖y i‖ ≤ 24 - 0.0203 := by
  set z : Fin n → E4 := fun i => (1 / 2 : ℝ) • y i with hz
  have hzs : Sep 1 z := half_sep y hsep
  have hzi : Function.Injective z := injective_of_sep one_pos hzs
  obtain ⟨R, hrow, hR⟩ := near_row j hj1 (by omega)
  obtain ⟨hq0, hq⟩ := K1_le_q j hj1 (by omega)
  set q := qu (Rf j)
  -- the first `j` points
  have hhead : ∀ i : Fin n, i.val < j → ‖y i‖ ≤ 2 + Rf j := by
    intro i hi
    exact (hmono (show i ≤ ⟨j - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))).trans hle
  have hZ : ∀ w ∈ head z j, 1 ≤ ‖w‖ ∧ ‖w‖ ≤ R := by
    intro w hw
    simp only [head, mem_image, mem_filter, mem_univ, true_and] at hw
    obtain ⟨i, hi, rfl⟩ := hw
    rw [hz]; simp only; rw [norm_half]
    constructor
    · linarith [hnorm i]
    · linarith [hhead i hi]
  have hcard : (head z j).card = j := head_card hzi hjn
  have hnear := H _ hrow (head z j) hcard hZ (head_sep hzs j)
  rw [head_sum hzi] at hnear
  have hGsum : ∑ i ∈ univ.filter (fun i : Fin n => i.val < j), G ‖y i‖ < 24 := by
    have : ∀ i : Fin n, g ‖z i‖ = G ‖y i‖ := by
      intro i; rw [hz]; simp only; rw [norm_half]; unfold g; ring_nf
    simp only [this] at hnear; linarith
  -- `K₁` on the first `j` points
  have hK1head : ∑ i ∈ univ.filter (fun i : Fin n => i.val < j), K1 ‖y i‖ ≤
      (1 + q) * ∑ i ∈ univ.filter (fun i : Fin n => i.val < j), G ‖y i‖ - q * j := by
    have hc : ((univ.filter (fun i : Fin n => i.val < j)).card : ℝ) = j := by
      rw [card_filter_val_lt hjn]
    calc ∑ i ∈ univ.filter (fun i : Fin n => i.val < j), K1 ‖y i‖
        ≤ ∑ i ∈ univ.filter (fun i : Fin n => i.val < j), ((1 + q) * G ‖y i‖ - q) := by
          apply sum_le_sum; intro i hi; simp only [mem_filter, mem_univ, true_and] at hi
          exact hq _ (hnorm i) (hhead i hi)
      _ = (1 + q) * ∑ i ∈ univ.filter (fun i : Fin n => i.val < j), G ‖y i‖ - q * j := by
          rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hc]; ring
  -- the later points
  have htail : ∑ i ∈ univ.filter (fun i : Fin n => ¬ i.val < j), K1 ‖y i‖ ≤
      ∑ k ∈ Ico j n, K1 (2 + Rf (k + 1)) := by
    refine sum_tail_le (fun i => K1 ‖y i‖) (fun m => K1 (2 + Rf m)) j (fun i hi => ?_)
    have := hup (i.val + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at this
    exact K1_anti (by linarith [Rf_nonneg (i.val + 1)]) this.le
  have htail32 : ∑ k ∈ Ico j n, K1 (2 + Rf (k + 1)) ≤ ∑ k ∈ Ico j 32, K1 (2 + Rf (k + 1)) :=
    sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right hn) (fun k _ _ => K1_nonneg _)
  have hnum := closing_numbers j hj1 (by omega)
  rw [← sum_filter_add_sum_filter_not univ (fun i : Fin n => i.val < j)]
  nlinarith [hK1head, htail, htail32, hGsum, hnum, hq0]

/-- **Lemma 3.6.** Let `28 ≤ n ≤ 32`, and let `n` points of `ℝ⁴` with norms `s_1 ≤ … ≤ s_n` in
`[2, 2.64)` and mutual distances at least `2` have `Σ K₁(s_i) > 24 − 0.0203`. Then `s_j > 2 + R_j`
for `28 ≤ j ≤ n`, where `(R₂₈, …, R₃₂) = (0.220, 0.320, 0.400, 0.470, 0.530)`. The paper assumes
`Σ K₁(s_i) ≥ 24`, which implies the hypothesis here, so this is the stronger statement. (From
Proposition 3.5; the point of rank `j` is `y ⟨j − 1, _⟩`, and `s_n < 2.64` is not needed.) -/
theorem lem_K1floors (H : PropNear) (_hn1 : 28 ≤ n) (hn : n ≤ 32) (hmono : Monotone (fun i => ‖y i‖))
    (hnorm : ∀ i, 2 ≤ ‖y i‖) (hsep : Sep 2 y) (hsum : 24 - 0.0203 < ∑ i, K1 ‖y i‖) :
    ∀ j (hj1 : 28 ≤ j) (hjn : j ≤ n), 2 + Rf j < ‖y ⟨j - 1, by omega⟩‖ := by
  have key : ∀ m, ∀ j (hj1 : 28 ≤ j) (hjn : j ≤ n),
      n - j = m → 2 + Rf j < ‖y ⟨j - 1, by omega⟩‖ := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro j hj1 hjn hm
      by_contra hcon
      push Not at hcon
      have := k1floors_step y H hn hmono hnorm hsep j hj1 hjn hcon
        (fun k hk1 hk2 => ih (n - k) (by omega) k (by omega) hk2 rfl)
      linarith
  exact fun j hj1 hjn => key (n - j) j hj1 hjn rfl

end Main

end D4Packing.CasePairs
