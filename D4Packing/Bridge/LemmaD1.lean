/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Bridge.Defs

/-!
# Lemma D.1 and the first statement of Lemma 5.6

The inequality (D.1), `Σ_{i<j} Z_k(x_ij) ≥ −12` for `k ≥ 1`, from Lemma 4.1 (a); Lemma D.1, the
lower bound `𝓕 ≥ 276 c̃ − 12 Σ_k c_k − λ b̃` from an inequality `𝓗 + λũ ≥ c̃ + Σ_k c_k Z_k` on
`[−1, a]`; and the first statement of Lemma 5.6, the upper bound `𝓕 ≤ 552 c_0 + 24 Σ_k c_k` from
`c_0 − Σ_k c_k Z_k ≥ 𝓗/2` on `[−1, a]`. Here `x_ij = ⟨w_i, w_j⟩` and `Z_k = U_k/(k + 1)`.
-/

namespace D4Packing.Bridge
open Finset

theorem Uk_one : ∀ k : ℕ, D4Packing.TwoClass.Uk k 1 = (k : ℝ) + 1 ∧
    D4Packing.TwoClass.Uk (k + 1) 1 = (k : ℝ) + 2 := by
  intro k
  induction k with
  | zero => constructor <;> simp [D4Packing.TwoClass.Uk]
  | succ k ih =>
    refine ⟨by rw [ih.2]; push_cast; ring, ?_⟩
    simp only [D4Packing.TwoClass.Uk, ih.1, ih.2]
    push_cast; ring

theorem Zk_one (k : ℕ) : Zk k 1 = 1 := by
  unfold Zk
  rw [(Uk_one k).1]
  have : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- Lemma 4.1 (a) applied with all weights `1`, as in the proof of Lemma 5.6. -/
theorem sum_Zk_nonneg (k : ℕ) (hk : 1 ≤ k) (W : Fin 24 → E4) (hW : ∀ i, ‖W i‖ = 1) :
    0 ≤ ∑ i, ∑ j, Zk k (inner ℝ (W i) (W j)) := by
  have h := D4Packing.KernelPSD.zonalPSD k hk 24 W (fun _ => 1) hW
  have e : ∑ i, ∑ j, Zk k (inner ℝ (W i) (W j))
      = (∑ i, ∑ j,
          (1 : ℝ) * 1 * D4Packing.TwoClass.Uk k (inner ℝ (W i) (W j))) / ((k : ℝ) + 1) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold Zk; ring
  rw [e]
  exact div_nonneg h (by positivity)

/-- **(D.1).** For `k ≥ 1`, `Σ_{i<j} Z_k(x_ij) ≥ −12`. (For any 24 unit vectors; the middle
term `½(‖Σ_i f_i‖² − 24)` of (D.1) is not stated.) -/
theorem eq_zonal12 (k : ℕ) (hk : 1 ≤ k) (W : Fin 24 → E4) (hW : ∀ i, ‖W i‖ = 1) :
    -12 ≤ pairSum (Zk k) W := by
  have h := sum_Zk_nonneg k hk W hW
  have hs := sum_sum_eq_two_psum (fun i j => Zk k (inner ℝ (W i) (W j)))
    (fun i j => by rw [real_inner_comm])
  have hd : ∑ i : Fin 24, Zk k (inner ℝ (W i) (W i)) = 24 := by
    have : ∀ i : Fin 24, Zk k (inner ℝ (W i) (W i)) = 1 := fun i => by
      rw [inner_self_of_unit (hW i), Zk_one]
    rw [Finset.sum_congr rfl fun i _ => this i]
    simp
  rw [hs, hd] at h
  unfold pairSum
  linarith

theorem pairSum_lin (ct : ℝ) (K : ℕ) (c : ℕ → ℝ) (W : Fin 24 → E4) :
    pairSum (fun t => ct + ∑ k ∈ Finset.Icc 1 K, c k * Zk k t) W
      = 276 * ct + ∑ k ∈ Finset.Icc 1 K, c k * pairSum (Zk k) W := by
  unfold pairSum
  rw [psum_add (fun _ _ => ct), psum_const, psum_finset_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [psum_const_mul]

/-- **Lemma D.1.** Let `λ ≥ 0`, `c_1, …, c_K ≥ 0` and `c̃ ∈ ℝ`, and let `ũ` be a function on
`[−1, a]` with `Σ_{i<j} ũ(x_ij) ≤ b̃`. If `𝓗 + λũ ≥ c̃ + Σ_k c_k Z_k` on `[−1, a]`, then
`𝓕 ≥ 276 c̃ − 12 Σ_k c_k − λ b̃`. (For a code `W` at cap `a` with `a` any real, where Appendix D
has `a = 318/625`; `K` is `k_max` and `ũ` is a function on `ℝ`.) -/
theorem lem_onevar (a : ℝ) (W : Fin 24 → E4) (hW : IsCode a W) (lam : ℝ) (hlam : 0 ≤ lam) (K : ℕ)
    (c : ℕ → ℝ) (hc : ∀ k, 1 ≤ k → k ≤ K → 0 ≤ c k) (ct : ℝ) (u : ℝ → ℝ) (b : ℝ)
    (hu : pairSum u W ≤ b)
    (hineq : ∀ t : ℝ, -1 ≤ t → t ≤ a → ct + ∑ k ∈ Finset.Icc 1 K,
        c k * Zk k t ≤ hfun t + lam * u t) :
    276 * ct - 12 * ∑ k ∈ Finset.Icc 1 K, c k - lam * b ≤ Fen W := by
  have h1 : pairSum (fun t => ct + ∑ k ∈ Finset.Icc 1 K, c k * Zk k t) W
      ≤ pairSum (fun t => hfun t + lam * u t) W := by
    unfold pairSum
    refine psum_mono fun i j hij => ?_
    exact hineq _ (neg_one_le_inner (hW.unit i) (hW.unit j)) (hW.cap i j hij.ne)
  have h2 : pairSum (fun t => hfun t + lam * u t) W = Fen W + lam * pairSum u W := by
    unfold Fen pairSum
    rw [psum_add (fun i j => hfun (inner ℝ (W i) (W j))), psum_const_mul]
  rw [pairSum_lin, h2] at h1
  have h3 : ∑ k ∈ Finset.Icc 1 K, c k * (-12) ≤ ∑ k ∈ Finset.Icc 1 K, c k * pairSum (Zk k) W := by
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    exact mul_le_mul_of_nonneg_left (eq_zonal12 k hk.1 W hW.unit) (hc k hk.1 hk.2)
  rw [← Finset.sum_mul] at h3
  have h4 : lam * pairSum u W ≤ lam * b := mul_le_mul_of_nonneg_left hu hlam
  linarith

/-- **Lemma 5.6, first statement.** Let `a ≤ 1`, `c_0 ∈ ℚ`, `c_1, …, c_K ≥ 0` and
`p̂ = c_0 − Σ_{k=1}^{K} c_k Z_k`. If `p̂ ≥ 𝓗/2` on `[−1, a]`, then every `(4,24,a)` code has
`𝓕 ≤ 552 c_0 + 24 Σ_k c_k`. (`K` is `k_max`.) -/
theorem lem_fmax_first (a : ℝ) (_ha : a ≤ 1) (c0 : ℚ) (K : ℕ) (c : ℕ → ℝ)
    (hc : ∀ k, 1 ≤ k → k ≤ K → 0 ≤ c k)
    (hp : ∀ t : ℝ, -1 ≤ t → t ≤ a → hfun t / 2 ≤ (c0 : ℝ) - ∑ k ∈ Finset.Icc 1 K, c k * Zk k t)
    (W : Fin 24 → E4) (hW : IsCode a W) :
    Fen W ≤ 552 * (c0 : ℝ) + 24 * ∑ k ∈ Finset.Icc 1 K, c k := by
  have h1 : pairSum (fun t => hfun t / 2) W
      ≤ pairSum (fun t => (c0 : ℝ) + ∑ k ∈ Finset.Icc 1 K, (-c k) * Zk k t) W := by
    unfold pairSum
    refine psum_mono fun i j hij => ?_
    have := hp _ (neg_one_le_inner (hW.unit i) (hW.unit j)) (hW.cap i j hij.ne)
    simp only [neg_mul, Finset.sum_neg_distrib]
    linarith
  have h2 : pairSum (fun t => hfun t / 2) W = (1 / 2) * Fen W := by
    unfold Fen pairSum
    rw [← psum_const_mul]
    congr 1
    funext i j
    ring
  rw [pairSum_lin, h2] at h1
  have h3 : ∑ k ∈ Finset.Icc 1 K, (-c k) * pairSum (Zk k) W ≤ ∑ k ∈ Finset.Icc 1 K, c k * 12 := by
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have := mul_le_mul_of_nonneg_left (eq_zonal12 k hk.1 W hW.unit) (hc k hk.1 hk.2)
    linarith
  rw [← Finset.sum_mul] at h3
  linarith

end D4Packing.Bridge
