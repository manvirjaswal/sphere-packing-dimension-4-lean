/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.LemmaA1

/-!
# The tail of the series of `Φ`

The bound `q_j ≤ (j+1)/6` of Lemma A.1, and a lower bound of `Φ(z₀) − Φ(z₁)` for
`0 ≤ z₀ ≤ z₁ ≤ 2/3` by a truncation with upper bounds of the coefficients up to `N`. The tail is
bounded with `Σ_{n>N} n(n+1)(2/3)ⁿ = g(N+1)`, `g(n) = (2/3)ⁿ(3n² + 15n + 36)`, by telescoping; at
`N = ν` this is the bound by `ε₁` in the proof of Lemma A.4.
-/

namespace D4Packing.Scalar

open intervalIntegral Real Finset D4Packing.CellBounds Filter D4Packing.PackingBounds

theorem Jint_nonneg (n : ℕ) : 0 ≤ Jint n := by
  unfold Jint
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro x _
  have := one_add_sq_pos x
  exact div_nonneg (Even.pow_nonneg ⟨n + 1, by ring⟩ x) (by positivity)

theorem cR_le (n : ℕ) : cR n ≤ n + 1 := by
  induction n with
  | zero => simp [cR]
  | succ n ih =>
    unfold cR at ih ⊢
    rw [prod_range_succ]
    have hpos : 0 ≤ ∏ k ∈ range n, ((3 / 2 + (k : ℝ)) / ((k : ℝ) + 1)) := by
      apply prod_nonneg; intro k _; positivity
    have hf : (3 / 2 + (n : ℝ)) / ((n : ℝ) + 1) ≤ ((n : ℝ) + 2) / ((n : ℝ) + 1) := by
      apply div_le_div_of_nonneg_right (by linarith) (by positivity)
    calc (∏ k ∈ range n, ((3 / 2 + (k : ℝ)) / ((k : ℝ) + 1))) * ((3 / 2 + (n : ℝ)) / ((n : ℝ) + 1))
        ≤ ((n : ℝ) + 1) * (((n : ℝ) + 2) / ((n : ℝ) + 1)) :=
          mul_le_mul ih hf (by positivity) (by positivity)
      _ = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; field_simp; ring

/-- **Lemma A.1**, the bound `q_j ≤ (j+1)/6` (here for every `j`). -/
theorem qR_le (n : ℕ) : qR n ≤ ((n : ℝ) + 1) / 6 := by
  unfold qR
  have hpi := pi_gt_three
  have hA : Acst = 1179 / 100 := rfl
  have hJ := Jint_nonneg n
  have hc := cR_le n
  have hc1 := cR_ge_one n
  have h1 : 0 ≤ 6 * Acst / π ^ 2 * ((n : ℝ) + 1) * Jint n := by rw [hA]; positivity
  have h2 : (Acst - 8) / (8 * π) ≤ 1 / 6 := by
    rw [hA, div_le_iff₀ (by positivity)]; nlinarith
  have h3 : 0 ≤ (Acst - 8) / (8 * π) := by rw [hA]; apply div_nonneg <;> norm_num; linarith
  calc (Acst - 8) / (8 * π) * cR n - 6 * Acst / π ^ 2 * ((n : ℝ) + 1) * Jint n
      ≤ (Acst - 8) / (8 * π) * cR n := by linarith
    _ ≤ 1 / 6 * ((n : ℝ) + 1) := mul_le_mul h2 hc (by linarith) (by norm_num)
    _ = ((n : ℝ) + 1) / 6 := by ring

/-- For `0 ≤ y ≤ x ≤ M`, `xⁿ − yⁿ ≤ n M^(n−1) (x − y)`, in the form `M (xⁿ − yⁿ) ≤ n Mⁿ (x − y)`. -/
theorem pow_sub_pow_le {x y M : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hxM : x ≤ M) :
    ∀ n : ℕ, M * (x ^ n - y ^ n) ≤ n * M ^ n * (x - y)
  | 0 => by simp
  | n + 1 => by
    have ih := pow_sub_pow_le hy hyx hxM n
    have hx : 0 ≤ x := hy.trans hyx
    have hM : 0 ≤ M := hx.trans hxM
    have e : x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + y ^ n * (x - y) := by ring
    have hd : 0 ≤ x ^ n - y ^ n := sub_nonneg.mpr (pow_le_pow_left₀ hy hyx n)
    have hyn : y ^ n ≤ M ^ n := pow_le_pow_left₀ hy (hyx.trans hxM) n
    have hxy : 0 ≤ x - y := sub_nonneg.mpr hyx
    rw [e]
    have h1 : M * (x * (x ^ n - y ^ n)) ≤ M * (n * M ^ n * (x - y)) := by
      rw [show M * (x * (x ^ n - y ^ n)) = x * (M * (x ^ n - y ^ n)) by ring]
      calc x * (M * (x ^ n - y ^ n)) ≤ M * (M * (x ^ n - y ^ n)) :=
            mul_le_mul_of_nonneg_right hxM (mul_nonneg hM hd)
        _ ≤ M * (n * M ^ n * (x - y)) := mul_le_mul_of_nonneg_left ih hM
    have h2 : M * (y ^ n * (x - y)) ≤ M * (M ^ n * (x - y)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hyn hxy) hM
    have e2 : ((n + 1 : ℕ) :
        ℝ) * M ^ (n + 1) * (x - y) = M * (n * M ^ n * (x - y)) + M * (M ^ n * (x - y)) := by
      push_cast; ring
    have e3 : M * (x * (x ^ n - y ^ n) + y ^ n *
        (x - y)) = M * (x * (x ^ n - y ^ n)) + M * (y ^ n * (x - y)) := by
      ring
    rw [e2, e3]
    linarith [h1, h2]

/-- `g(n) = (2/3)ⁿ (3n² + 15n + 36)`, so that `Σ_{m ≥ n} m(m+1)(2/3)ᵐ = g(n)`. -/
noncomputable def gT (n : ℕ) : ℝ := (2 / 3 : ℝ) ^ n * (3 * (n : ℝ) ^ 2 + 15 * n + 36)

theorem gT_step (n : ℕ) : (n : ℝ) * (n + 1) * (2 / 3 : ℝ) ^ n = gT n - gT (n + 1) := by
  unfold gT; push_cast; rw [pow_succ]; ring

theorem gT_nonneg (n : ℕ) : 0 ≤ gT n := by unfold gT; positivity

/-- For `0 ≤ z₀ ≤ z₁ ≤ 2/3` and `qh n ≥ qₙ` for `n ≤ N`,
`Φ(z₀) − Φ(z₁) ≥ Σ_{n ≤ N} qhₙ (z₀ⁿ − z₁ⁿ) − (z₁ − z₀) g(N+1)/4`. -/
theorem Phi_diff_ge2 {z0 z1 : ℝ} (h0 : 0 ≤ z0) (h01 : z0 ≤ z1) (h1 : z1 ≤ 2 / 3) (N : ℕ) (qh :
    ℕ → ℝ)
    (hqh : ∀ n ≤ N, qR n ≤ qh n) :
    ∑ n ∈ range (N + 1), qh n * (z0 ^ n - z1 ^ n) - (z1 - z0) * gT (N +
        1) / 4 ≤ Phi z0 - Phi z1 := by
  have hS : HasSum (fun n => qR n * (z0 ^ n - z1 ^ n)) (Phi z0 - Phi z1) := by
    have h := hasSum_Phi_diff h0 h01 (by linarith)
    convert h.neg using 1
    · funext n; ring
    · ring
  have hd : ∀ n : ℕ, 0 ≤ z1 ^ n - z0 ^ n := fun n => sub_nonneg.mpr (pow_le_pow_left₀ h0 h01 n)
  have hterm : ∀ n : ℕ, -((z1 - z0) / 4 *
      ((n : ℝ) * (n + 1) * (2 / 3 : ℝ) ^ n)) ≤ qR n * (z0 ^ n - z1 ^ n) := by
    intro n
    have hp := pow_sub_pow_le h0 h01 h1 n
    have hq := qR_le n
    have hq0 : 0 ≤ ((n : ℝ) + 1) / 6 := by positivity
    -- `qₙ (z₁ⁿ − z₀ⁿ) ≤ ((n+1)/6) (z₁ⁿ − z₀ⁿ) ≤ ((n+1)/6) (3/2) n (2/3)ⁿ (z₁ − z₀)`
    have a1 : qR n * (z1 ^ n - z0 ^ n) ≤ ((n : ℝ) + 1) / 6 * (z1 ^ n - z0 ^ n) :=
      mul_le_mul_of_nonneg_right hq (hd n)
    have a2 : (z1 ^ n - z0 ^ n) ≤ 3 / 2 * (n * (2 / 3 : ℝ) ^ n * (z1 - z0)) := by linarith
    have a3 := mul_le_mul_of_nonneg_left a2 hq0
    nlinarith [a1, a3]
  have hpart : ∀ M, N + 1 ≤ M → ∑ n ∈ range (N + 1), qh n * (z0 ^ n - z1 ^ n) -
      (z1 - z0) * (gT (N + 1) - gT M) / 4 ≤ ∑ n ∈ range M, qR n * (z0 ^ n - z1 ^ n) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
      have : ∑ n ∈ range (N + 1), qh n * (z0 ^ n - z1 ^ n) ≤ ∑ n ∈ range (N + 1), qR n * (z0 ^ n -
          z1 ^ n) := by
        apply sum_le_sum; intro n hn
        have := hqh n (by simp at hn; omega)
        have := hd n
        nlinarith
      simpa using this
    | succ M hM ih =>
      have e := Finset.sum_range_succ (fun n => qR n * (z0 ^ n - z1 ^ n)) M
      have ht := hterm M
      rw [gT_step] at ht
      linarith
  have hlim := hS.tendsto_sum_nat
  apply ge_of_tendsto hlim
  rw [eventually_atTop]
  refine ⟨N + 1, fun M hM => ?_⟩
  have := hpart M hM
  have := gT_nonneg M
  have : 0 ≤ z1 - z0 := by linarith
  nlinarith

end D4Packing.Scalar
