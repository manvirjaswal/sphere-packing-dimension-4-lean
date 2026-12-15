/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.FExpectation
import D4Packing.Flags.Scalar.Ineq24Poly

/-!
# The `λ`-integral part of `Ψ_a − Ψ₀`, truncated

The first sum in the proof of Lemma A.4, pointwise in `z`: for `0 ≤ a < 1`, `B = 1 − a` and
`0 ≤ z ≤ L₃(a)`, `ω₀(z) − ω_a(z) ≥ Σ_{j ≤ 42} Σ_{i ≤ 42−j} α_ij (1 − Bⁱ) zʲ`, where here
`α_ij = (i+j+1) C(i+j,i) 2^(−i−j−2) I_ij` and `I_ij = ∫₀¹ λ^(2+2j) (1−λ²)ⁱ dλ`; the `α_ij` of
(A.2) is `(6A/π²)` times this one. The proof expands `1/(2−x)²` in powers of `x/2` with
`x = B(1−λ²) + λ²z`, drops the terms of total degree above `ν = 42`, which are nonnegative, and
integrates.
-/

namespace D4Packing.Scalar

open Real D4Packing.CellBounds Finset intervalIntegral D4Packing.PackingBounds

theorem inv_sq_hasSum {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 2) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) / 2 ^ (n + 2) * x ^ n) (1 / (2 - x) ^ 2) := by
  have h := hasSum_succ_mul_geom (r := x / 2) (by positivity) (by linarith)
  have hx : (2 : ℝ) - x ≠ 0 := by linarith
  have hx2 : (1 : ℝ) - x / 2 ≠ 0 := by linarith
  have e : 1 / (2 - x) ^ 2 = (1 / 4) * (1 / (1 - x / 2) ^ 2) := by field_simp; ring
  rw [e]
  convert h.mul_left (1 / 4) using 1
  funext n; rw [div_pow, pow_add]; field_simp; ring

/-- Pointwise in `λ`: the truncated expansion is below the difference of the two integrands. -/
theorem integrand_diff_ge {B z l : ℝ} (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    ∑ n ∈ range 43, l ^ 2 * (((n : ℝ) + 1) / 2 ^ (n + 2)) *
        (((1 - l ^ 2) + l ^ 2 * z) ^ n - (B * (1 - l ^ 2) + l ^ 2 * z) ^ n)
      ≤ l ^ 2 / (2 - ((1 - l ^ 2) + l ^ 2 * z)) ^ 2 - l ^ 2 / (2 -
          (B * (1 - l ^ 2) + l ^ 2 * z)) ^ 2 := by
  have hl2 : 0 ≤ l ^ 2 := sq_nonneg l
  have hl2' : l ^ 2 ≤ 1 := by nlinarith
  have hm : 0 ≤ 1 - l ^ 2 := by linarith
  have ha0 : 0 ≤ B * (1 - l ^ 2) + l ^ 2 * z := by positivity
  have hxa : B * (1 - l ^ 2) + l ^ 2 * z ≤ (1 - l ^ 2) + l ^ 2 * z := by nlinarith
  have hx01 : (1 - l ^ 2) + l ^ 2 * z ≤ 1 := by nlinarith
  have h0 := inv_sq_hasSum (ha0.trans hxa) (by linarith)
  have ha := inv_sq_hasSum ha0 (by linarith)
  have hd := (h0.sub ha).mul_left (l ^ 2)
  have e : l ^ 2 / (2 - ((1 - l ^ 2) + l ^ 2 * z)) ^ 2 - l ^ 2 / (2 -
      (B * (1 - l ^ 2) + l ^ 2 * z)) ^ 2 =
      l ^ 2 * (1 / (2 - ((1 - l ^ 2) + l ^ 2 * z)) ^ 2 - 1 / (2 - (B * (1 - l ^ 2) + l ^ 2 * z)) ^
          2) := by ring
  rw [e]
  have hd' : HasSum (fun n : ℕ => l ^ 2 * (((n : ℝ) + 1) / 2 ^ (n + 2)) *
      (((1 - l ^ 2) + l ^ 2 * z) ^ n - (B * (1 - l ^ 2) + l ^ 2 * z) ^ n))
      (l ^ 2 *
          (1 / (2 - ((1 - l ^ 2) + l ^ 2 * z)) ^ 2 - 1 / (2 - (B * (1 - l ^ 2) + l ^ 2 * z)) ^
          2)) := by
    convert hd using 1; funext n; ring
  apply sum_le_hasSum (range 43) _ hd'
  intro n _
  have : (B * (1 - l ^ 2) + l ^ 2 * z) ^ n ≤ ((1 - l ^ 2) + l ^ 2 *
      z) ^ n := pow_le_pow_left₀ ha0 hxa n
  have : 0 ≤ ((n : ℝ) + 1) / 2 ^ (n + 2) := by positivity
  have : 0 ≤ ((1 - l ^ 2) + l ^ 2 * z) ^ n - (B * (1 - l ^ 2) + l ^ 2 * z) ^ n := by linarith
  positivity

/-- `I_ij = ∫₀¹ λ^(2+2j) (1−λ²)ⁱ dλ = Σ_{m ≤ i} C(i,m) (−1)^m / (2j+2m+3)`. -/
theorem Iq_eq (i j : ℕ) : ∫ l in (0 : ℝ)..1, l ^ (2 + 2 * j) * (1 - l ^ 2) ^ i = (Iq i j : ℝ) := by
  have e : ∀ l : ℝ, l ^ (2 + 2 * j) * (1 - l ^ 2) ^ i =
      ∑ m ∈ range (i + 1), ((i.choose m : ℝ) * (-1) ^ m) * l ^ (2 + 2 * j + 2 * m) := by
    intro l
    have := add_pow (-l ^ 2) (1 : ℝ) i
    rw [show (1 : ℝ) - l ^ 2 = -l ^ 2 + 1 by ring, this, mul_sum]
    apply sum_congr rfl
    intro m _
    rw [one_pow, mul_one, neg_pow, ← pow_mul, pow_add l (2 + 2 * j)]
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum (fun m _ =>
      by apply Continuous.intervalIntegrable; fun_prop)]
  unfold Iq
  simp only [binN_eq]
  rw [accS_cast]
  apply sum_congr rfl
  intro m _
  rw [intervalIntegral.integral_const_mul, integral_pow]
  push_cast
  field_simp
  ring

/-- `∫₀¹ λ² ((1−λ²) + λ²z)ⁿ − λ² (B(1−λ²) + λ²z)ⁿ dλ = Σ_{i ≤ n} C(n,i) (1 − Bⁱ) z^(n−i) I_{i,n−i}`
by the binomial formula under the integral. -/
theorem int_diff_pow (B z : ℝ) (n : ℕ) :
    ∫ l in (0 : ℝ)..1, l ^ 2 * (((1 - l ^ 2) + l ^ 2 * z) ^ n - (B * (1 - l ^ 2) + l ^ 2 * z) ^ n) =
      ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (1 - B ^ i) * z ^ (n - i) * (Iq i (n - i) : ℝ) := by
  have e : ∀ l : ℝ, l ^ 2 * (((1 - l ^ 2) + l ^ 2 * z) ^ n - (B * (1 - l ^ 2) + l ^ 2 * z) ^ n) =
      ∑ i ∈ range (n + 1), ((n.choose i : ℝ) * (1 - B ^ i) * z ^ (n - i)) *
        (l ^ (2 + 2 * (n - i)) * (1 - l ^ 2) ^ i) := by
    intro l
    rw [add_pow, add_pow, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [pow_add l 2 (2 * (n - i)), pow_mul]
    simp only [mul_pow]
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
      by apply Continuous.intervalIntegrable; fun_prop)]
  apply sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_const_mul, Iq_eq]


/-- The `λ`-integral part of `Ψ_a − Ψ₀` is at least its expansion truncated at total degree `42`
(first sum in the proof of Lemma A.4). -/
theorem omg_diff_ge {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hz0 : 0 ≤ z) (hz1 : z ≤ Lm 3 a) :
    ∑ n ∈ range 43, ((n : ℝ) + 1) / 2 ^ (n + 2) *
        ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (1 - (1 - a) ^ i) * z ^ (n - i) * (Iq i (n - i) : ℝ)
      ≤ omgA 0 z - omgA a z := by
  have hz1' : z ≤ 1 := by
    have h1 := Lm3_le ha0 ha1.le
    have e : Lm 3 0 = 2 / 3 := by rw [Lm3_val]; norm_num
    linarith
  have hgap : z < 1 - a := by have := gapA ha1; linarith
  have hd0 : ∀ l : ℝ, 0 < 1 + 0 + l ^ 2 * (1 - 0 - z) := fun l => by nlinarith [sq_nonneg l]
  have hda : ∀ l : ℝ, 0 < 1 + a + l ^ 2 * (1 - a - z) := fun l => by nlinarith [sq_nonneg l]
  have c0 : Continuous fun l : ℝ => l ^ 2 / (1 + 0 + l ^ 2 * (1 - 0 - z)) ^ 2 :=
    Continuous.div (by fun_prop) (by fun_prop) (fun l => (pow_pos (hd0 l) 2).ne')
  have ca : Continuous fun l : ℝ => l ^ 2 / (1 + a + l ^ 2 * (1 - a - z)) ^ 2 :=
    Continuous.div (by fun_prop) (by fun_prop) (fun l => (pow_pos (hda l) 2).ne')
  unfold omgA
  rw [← intervalIntegral.integral_sub (c0.intervalIntegrable _ _) (ca.intervalIntegrable _ _)]
  have hint : ∫ l in (0 : ℝ)..1, ∑ n ∈ range 43, l ^ 2 * (((n : ℝ) + 1) / 2 ^ (n + 2)) *
        (((1 - l ^ 2) + l ^ 2 * z) ^ n - ((1 - a) * (1 - l ^ 2) + l ^ 2 * z) ^ n) =
      ∑ n ∈ range 43, ((n : ℝ) + 1) / 2 ^ (n + 2) *
        ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (1 - (1 - a) ^ i) * z ^ (n - i) * (Iq i (n - i) :
            ℝ) := by
    rw [intervalIntegral.integral_finsetSum (fun n _ =>
        by apply Continuous.intervalIntegrable; fun_prop)]
    apply sum_congr rfl
    intro n _
    rw [← int_diff_pow (1 - a) z n, ← intervalIntegral.integral_const_mul]
    congr 1; funext l; ring
  rw [← hint]
  apply intervalIntegral.integral_mono_on zero_le_one
  · apply Continuous.intervalIntegrable; fun_prop
  · exact (c0.sub ca).intervalIntegrable _ _
  intro l hl
  have h := integrand_diff_ge (B := 1 - a) (z := z) (l :=
      l) (by linarith) (by linarith) hz0 hz1' hl.1 hl.2
  have e0 : (1 + 0 + l ^ 2 * (1 - 0 - z)) = 2 - ((1 - l ^ 2) + l ^ 2 * z) := by ring
  have ea : (1 + a + l ^ 2 * (1 - a - z)) = 2 - ((1 - a) * (1 - l ^ 2) + l ^ 2 * z) := by ring
  simp only [e0, ea]
  exact h

theorem alpha_cast (i j : ℕ) : (alphaQ i j : ℝ) =
    (((i + j : ℕ) : ℝ) + 1) / 2 ^ (i + j + 2) * ((i + j).choose i : ℝ) * (Iq i j : ℝ) := by
  unfold alphaQ; simp only [binN_eq]; push_cast; ring

/-- The truncated sum regrouped by powers `zʲ`, with inner index `i ≤ 42 − j`, as in the
polynomial of (2.4). -/
theorem omg_sum_flip (B z : ℝ) :
    ∑ n ∈ range 43, ((n : ℝ) + 1) / 2 ^ (n + 2) *
        ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (1 - B ^ i) * z ^ (n - i) * (Iq i (n - i) : ℝ)
      = ∑ j ∈ range 43, z ^ j * ∑ i ∈ range (43 - j), (alphaQ i j : ℝ) * (1 - B ^ i) := by
  set f : ℕ → ℕ → ℝ := fun i j => (alphaQ i j : ℝ) * (1 - B ^ i) * z ^ j with hf
  have h1 : ∀ n ∈ range 43, ((n : ℝ) + 1) / 2 ^ (n + 2) *
      ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (1 - B ^ i) * z ^ (n - i) * (Iq i (n - i) : ℝ) =
      ∑ k ∈ range (n + 1), f (n - k) k := by
    intro n _
    rw [mul_sum, ← sum_range_reflect]
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    have hk' : n + 1 - 1 - k = n - k := by omega
    have hk'' : n - (n - k) = k := by omega
    have hk3 : n - k + k = n := by omega
    rw [hk', hk'', hf]
    simp only
    rw [alpha_cast, hk3, Nat.choose_symm (by omega : k ≤ n)]
    ring
  rw [sum_congr rfl h1, sum_range_diag_flip 43 (fun a b => f b a)]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [hf]; ring

end D4Packing.Scalar
