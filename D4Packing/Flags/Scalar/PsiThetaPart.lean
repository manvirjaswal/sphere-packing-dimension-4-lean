/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.PsiLambdaPart
import D4Packing.Flags.Scalar.Tail

/-!
# The `θ` part of `Ψ_a − Ψ₀`, truncated

The second sum in the proof of Lemma A.4, pointwise in `z`: for `0 < a < 1`, `B = 1 − a`,
`0 ≤ z ≤ L₃(a)`, `y = z/B`, and a number `P` with `B² P ≤ W(a)/B^(3/2)` and either `a ≥ 1/4` or
`B³ ≤ B² P` (in the use, `P = P_w(a)` by Lemma A.2, or `P = 0`),
`Z₀ (W(a) θ_a(z) − θ₀(z)) ≥ Z₀ Σ_{j ≤ 42} c_j (B² P yʲ − zʲ) − a ε₂`, with `Z₀ = (A−8)/(8π)` and
`c_j = Π_{k<j} (3/2+k)/(k+1)`, so that the `Z_j` of (A.2) is `Z₀ c_j`. The terms with `j > 42` are
nonnegative when `B³ ≤ B² P`, and cost at most `a ε₂` when `a ≥ 1/4`.
-/

namespace D4Packing.Scalar

open Real D4Packing.CellBounds Finset D4Packing.PackingBounds

theorem Z0_pos : 0 < (Acst - 8) / (8 * π) := by
  have : Acst = 1179 / 100 := rfl
  rw [this]; apply div_pos (by norm_num); positivity

theorem Z0_le : (Acst - 8) / (8 * π) ≤ 1 / 6 := by
  have hA : Acst = 1179 / 100 := rfl
  have hpi := pi_gt_three
  rw [hA, div_le_iff₀ (by positivity)]; nlinarith

theorem WA_nonneg (a : ℝ) : 0 ≤ WA a := by
  unfold WA; exact div_nonneg (K1_nonneg _) (Real.sqrt_nonneg _)

theorem cR_nonneg (n : ℕ) : 0 ≤ cR n := by
  unfold cR; apply prod_nonneg; intro k _; positivity

/-- `Σ_{n≥0} (n+44) (2/3)^(n+43) = 138 (2/3)^43`. -/
theorem tail_geom : HasSum (fun n : ℕ =>
    ((n : ℝ) + 44) * (2 / 3) ^ (n + 43)) (138 * (2 / 3) ^ 43) := by
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 2 / 3)
    (by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num)
  have h2 := hasSum_geometric_of_lt_one (r := (2 : ℝ) / 3) (by norm_num) (by norm_num)
  have h := (h1.add (h2.mul_left 44)).mul_left ((2 / 3 : ℝ) ^ 43)
  convert h using 1
  · funext n; rw [pow_add]; ring
  · norm_num

theorem thtA_zero (z : ℝ) : thtA 0 z = tht z := by unfold thtA tht; simp

/-- `θ_a(z) = B^(−3/2) θ(z/B)`, the factor `t⁻³ = B^(−3/2)(1 − z/B)^(−3/2)` of (A.2). -/
theorem thtA_eq {a z : ℝ} (ha1 : a < 1) (hz : z < 1 - a) :
    thtA a z = 1 / (1 - a) ^ (3 / 2 : ℝ) * tht (z / (1 - a)) := by
  have hB : 0 < 1 - a := by linarith
  unfold thtA tht
  have e : 1 - a - z = (1 - a) * (1 - z / (1 - a)) := by field_simp
  have hy : 0 ≤ 1 - z / (1 - a) := by rw [sub_nonneg, div_le_one hB]; linarith
  rw [e, Real.mul_rpow hB.le hy]
  field_simp

/-- The `θ` part of `Ψ_a − Ψ₀` is at least its expansion truncated at `j = 42`, less `a ε₂`
(second sum in the proof of Lemma A.4). -/
theorem tht_part_ge {a z P : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hz0 : 0 ≤ z) (hz1 : z ≤ Lm 3 a)
    (hW : (1 - a) ^ 2 * P ≤ WA a / (1 - a) ^ (3 / 2 : ℝ))
    (hT : 1 / 4 ≤ a ∨ (1 - a) ^ 3 ≤ (1 - a) ^ 2 * P) :
    (Acst - 8) / (8 * π) * ∑ j ∈ range 43, cR j * ((1 - a) ^ 2 * P * (z / (1 - a)) ^ j - z ^
        j) - a * eps2Q
      ≤ (Acst - 8) / (8 * π) * (WA a * thtA a z - thtA 0 z) := by
  set B := 1 - a with hBdef
  have hB : 0 < B := by rw [hBdef]; linarith
  have hB1 : B ≤ 1 := by rw [hBdef]; linarith
  have hgap : z < B := by have := gapA ha1; rw [hBdef]; linarith
  have hz23 : z ≤ 2 / 3 := by
    have h1 := Lm3_le ha0.le ha1.le
    have e : Lm 3 0 = 2 / 3 := by rw [Lm3_val]; norm_num
    linarith
  set y := z / B with hydef
  have hy0 : 0 ≤ y := div_nonneg hz0 hB.le
  have hy1 : y < 1 := by rw [hydef, div_lt_one hB]; exact hgap
  have hzy : z = B * y := by rw [hydef]; field_simp
  set W := WA a / B ^ (3 / 2 : ℝ) with hWdef
  have hW0 : 0 ≤ W := div_nonneg (WA_nonneg a) (Real.rpow_nonneg hB.le _)
  -- the two binomial series
  have hs1 := (hasSum_tht hy0 hy1).mul_left W
  have hs2 := hasSum_tht hz0 (by linarith)
  have hs := hs1.sub hs2
  have hval : WA a * thtA a z - thtA 0 z = W * tht y - tht z := by
    rw [thtA_zero, thtA_eq ha1 hgap, hWdef]; ring
  rw [hval]
  set t : ℕ → ℝ := fun n => W * (cR n * y ^ n) - cR n * z ^ n with htdef
  have hsum : Summable t := hs.summable
  have hsplit := hsum.sum_add_tsum_nat_add 43
  rw [← hs.tsum_eq, ← hsplit]
  -- the first 43 terms
  have hfirst : ∑ j ∈ range 43, cR j * (B ^ 2 * P * y ^ j - z ^ j) ≤ ∑ i ∈ range 43, t i := by
    apply sum_le_sum
    intro j _
    rw [htdef]
    have := cR_nonneg j
    have : 0 ≤ y ^ j := pow_nonneg hy0 j
    nlinarith [mul_le_mul_of_nonneg_left hW (mul_nonneg (cR_nonneg j) (pow_nonneg hy0 j))]
  have hZ := Z0_pos
  have hZ6 := Z0_le
  have heps : (0 : ℝ) ≤ eps2Q := by unfold eps2Q; norm_num
  -- the tail
  have htail : -(a * eps2Q) ≤ (Acst - 8) / (8 * π) * ∑' i, t (i + 43) := by
    rcases hT with hA | hA
    · -- `a ≥ 1/4`: drop the part with `W`
      have hlow : ∀ i : ℕ, -(((i : ℝ) + 44) * (2 / 3) ^ (i + 43)) ≤ t (i + 43) := by
        intro i
        simp only [htdef]
        have h1 : cR (i + 43) ≤ ((i + 43 : ℕ) : ℝ) + 1 := cR_le (i + 43)
        have h2 : z ^ (i + 43) ≤ (2 / 3) ^ (i + 43) := pow_le_pow_left₀ hz0 hz23 _
        have h3 : 0 ≤ W * (cR (i + 43) * y ^ (i + 43)) :=
          mul_nonneg hW0 (mul_nonneg (cR_nonneg _) (pow_nonneg hy0 _))
        have h4 : 0 ≤ z ^ (i + 43) := pow_nonneg hz0 _
        push_cast at h1
        nlinarith [mul_le_mul h1 h2 h4
            (by linarith : (0 : ℝ) ≤ (i : ℝ) + 43 + 1), cR_nonneg (i + 43)]
      have hle := Summable.tsum_le_tsum hlow tail_geom.summable.neg ((summable_nat_add_iff 43).mpr
          hsum)
      rw [tsum_neg, tail_geom.tsum_eq] at hle
      have h138 : (1 / 6 : ℝ) * (138 * (2 / 3) ^ 43) ≤ a * eps2Q := by
        unfold eps2Q; nlinarith
      have hT0 : -(138 * (2 / 3) ^ 43 : ℝ) ≤ ∑' i, t (i + 43) := hle
      have hpos : (0 : ℝ) ≤ 138 * (2 / 3) ^ 43 := by positivity
      nlinarith
    · -- `B³ ≤ B² P`: every term of the tail is nonnegative
      have hnn : ∀ i : ℕ, 0 ≤ t (i + 43) := by
        intro i
        simp only [htdef]
        have hBj : B ^ (i + 43) ≤ B ^ 3 := pow_le_pow_of_le_one hB.le hB1 (by omega)
        have hzj : z ^ (i + 43) = B ^ (i + 43) * y ^ (i + 43) := by rw [hzy, mul_pow]
        have hyj : 0 ≤ y ^ (i + 43) := pow_nonneg hy0 _
        have hc := cR_nonneg (i + 43)
        have : B ^ (i + 43) ≤ W := by linarith [hA, hW]
        rw [hzj]
        nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg hc hyj)]
      have : 0 ≤ ∑' i, t (i + 43) := tsum_nonneg hnn
      nlinarith
  have hfirst' := mul_le_mul_of_nonneg_left hfirst hZ.le
  rw [mul_add]
  have e : ∀ j ∈ range 43, cR j * ((1 - a) ^ 2 * P * (z / (1 - a)) ^ j - z ^ j) =
      cR j * (B ^ 2 * P * y ^ j - z ^ j) := fun j _ => rfl
  rw [sum_congr rfl e]
  linarith

end D4Packing.Scalar
