/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib
import D4Packing.Marked.TwoClass.Kernels
import D4Packing.Marked.TwoClass.Pair3224

/-!
# Lemma 4.1 for `1 × 1` matrices, and the Gram determinant of three unit vectors

The statements `ZonalPSD` and `RootPSD` of Lemma 4.1 (a) and (b) for `1 × 1` matrices (proved in
`Positivity/Zonal` and `Positivity/Root`), and `gram3`: the Gram determinant of three unit vectors
is nonnegative.
-/

namespace D4Packing.TwoClass
open Finset D4Packing.TwoClassCount D4Packing.PackingBounds

/-- The statement of Lemma 4.1 (a) for `1 × 1` matrices: for every `k ≥ 1`, unit vectors
`x_1, …, x_n` of `ℝ⁴` and real `c_i`, `Σ_{i,j} c_i c_j U_k(⟨x_i, x_j⟩) ≥ 0` (with
`U_k = (k + 1) Z_k` in place of `Z_k`). -/
def ZonalPSD : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ (n : ℕ) (x : Fin n → E4) (cf : Fin n → ℝ), (∀ i, ‖x i‖ = 1) →
    0 ≤ ∑ i, ∑ j, cf i * cf j * Uk k (inner ℝ (x i) (x j))

/-- The statement of Lemma 4.1 (b) for `1 × 1` matrices and `e = 0`: for every `k ≥ 1`, unit vectors
`e, x_1, …, x_n` of `ℝ⁴` and real `c_j`, `Σ_{j,l} c_j c_l H_k(⟨e, x_j⟩, ⟨e, x_l⟩, ⟨x_j, x_l⟩) ≥ 0`,
the root being `e`. -/
def RootPSD : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ (n : ℕ) (e : E4) (x : Fin n → E4) (cf : Fin n → ℝ),
      ‖e‖ = 1 → (∀ i, ‖x i‖ = 1) →
    0 ≤ ∑ i, ∑ j, cf i * cf j * Hk k (inner ℝ e (x i)) (inner ℝ e (x j)) (inner ℝ (x i) (x j))

/-- The Gram determinant `1 + 2xyz − x² − y² − z²` of three unit vectors is nonnegative (the
condition on the triples in the sets `𝒟_τ` of Appendix F). -/
theorem gram3 (a b d : E4) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hd : ‖d‖ = 1) :
    0 ≤ 1 + 2 * inner ℝ a b * inner ℝ a d * inner ℝ b d - inner ℝ a b ^ 2 - inner ℝ a d ^ 2
      - inner ℝ b d ^ 2 := by
  have key : ∀ α β γ : ℝ, 0 ≤ α ^ 2 + β ^ 2 + γ ^ 2 + 2 * α * β * inner ℝ a b + 2 * α * γ *
      inner ℝ a d
      + 2 * β * γ * inner ℝ b d := by
    intro α β γ
    have h := real_inner_self_nonneg (x := α • a + β • b + γ • d)
    have haa : inner ℝ a a = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
    have hbb : inner ℝ b b = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
    have hdd : inner ℝ d d = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hd]; norm_num
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
        haa, hbb,
      hdd, real_inner_comm a b, real_inner_comm a d, real_inner_comm b d] at h
    nlinarith [h]
  set x := inner ℝ a b with hx
  set y := inner ℝ a d with hy
  set z := inner ℝ b d with hz
  have e : 1 + 2 * x * y * z - x ^ 2 - y ^ 2 - z ^ 2 =
      (1 - x ^ 2) * (1 - z ^ 2) - (y - x * z) ^ 2 := by ring
  have hD : 0 ≤ 1 - x ^ 2 := by nlinarith [key 1 (-x) 0]
  have hmul : 0 ≤ (1 - x ^ 2) * (1 + 2 * x * y * z - x ^ 2 - y ^ 2 - z ^ 2) := by
    nlinarith [key (x * z - y) (x * y - z) (1 - x ^ 2)]
  rcases hD.lt_or_eq with hpos | hzero
  · by_contra hc
    push_neg at hc
    nlinarith [mul_neg_of_pos_of_neg hpos hc]
  · have hw : y - x * z = 0 := by
      by_contra hw
      have h1 := key (-(1 / (y - x * z))) (x / (y - x * z)) 1
      have h2 : (-(1 / (y - x * z))) ^ 2 + (x / (y - x * z)) ^ 2 + 1 ^ 2
          + 2 * (-(1 / (y - x * z))) * (x / (y - x * z)) * x + 2 * (-(1 / (y - x * z))) * 1 * y
          + 2 * (x / (y - x * z)) * 1 * z = (1 - x ^ 2) / (y - x * z) ^ 2 - 1 := by
        field_simp
        ring
      rw [h2, ← hzero] at h1
      norm_num at h1
    rw [e, ← hzero, hw]
    norm_num

end D4Packing.TwoClass
