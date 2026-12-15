/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.PsiThetaPart

/-!
# The lower bound of `Ψ_a − Ψ₀` as a polynomial

The two truncated parts give a lower bound of `Ψ_a(z) − Ψ₀(z)` for `0 < a < 1` and
`0 ≤ z ≤ L₃(a)`. This bound equals `G(ξ, B)/(2+B)^42` with `B = 1 − a` and `ξ = (2+B) z/(2B)`,
where `G` is the polynomial of `Ineq24Poly` at `κ₁ = 1/π`, `κ₂ = 1/π²` (`eG0`, `eG1`, `eG2`); the
sign tests of `SignTest24` give `G ≥ 0`, hence the pointwise form of (2.4).
-/

namespace D4Packing.Scalar

open Real D4Packing.CellBounds Finset D4Packing.PackingBounds

theorem Acst_val : Acst = 1179 / 100 := rfl

theorem WA_zero : WA 0 = 1 := by unfold WA; simp [K1_two]

/-- The lower bound of `Ψ_a(z) − Ψ₀(z)` from the two truncated parts, for `B² P ≤ W(a)/B^(3/2)`
and either `a ≥ 1/4` or `B³ ≤ B² P`. -/
theorem psi_diff_ge {a z P : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hz0 : 0 ≤ z) (hz1 : z ≤ Lm 3 a)
    (hW : (1 - a) ^ 2 * P ≤ WA a / (1 - a) ^ (3 / 2 : ℝ))
    (hT : 1 / 4 ≤ a ∨ (1 - a) ^ 3 ≤ (1 - a) ^ 2 * P) :
    6 * Acst / π ^ 2 * ∑ j ∈ range 43, z ^ j * ∑ i ∈ range (43 - j), (alphaQ i j :
        ℝ) * (1 - (1 - a) ^ i)
      + (Acst - 8) / (8 * π) * ∑ j ∈ range 43, cR j * ((1 - a) ^ 2 * P * (z / (1 - a)) ^ j - z ^ j)
      - a * eps2Q ≤ PsiA a z - PsiA 0 z := by
  have h1 := omg_diff_ge ha0.le ha1 hz0 hz1
  rw [omg_sum_flip] at h1
  have h2 := tht_part_ge ha0 ha1 hz0 hz1 hW hT
  have hc : 0 ≤ 6 * Acst / π ^ 2 := by rw [Acst_val]; positivity
  have h1' := mul_le_mul_of_nonneg_left h1 hc
  have e : PsiA a z - PsiA 0 z = 6 * Acst / π ^ 2 * (omgA 0 z - omgA a z)
      + (Acst - 8) / (8 * π) * (WA a * thtA a z - thtA 0 z) := by
    unfold PsiA; rw [WA_zero]; ring
  rw [e]; linarith

/-! ## Values of the polynomial -/

theorem pv_append_single {α : Type} (ev : α → ℝ) (a : α) (x : ℝ) :
    ∀ l : List α, pv ev (l ++ [a]) x = pv ev l x + x ^ l.length * ev a
  | [] => by simp [pv]
  | b :: l => by
    simp only [List.cons_append, pv, pv_append_single ev a x l, List.length_cons, pow_succ]; ring

theorem ev2q_rows (f : ℕ → List ℚ) (x y : ℝ) :
    ∀ n : ℕ, ev2q ((List.range n).map f) x y = ∑ j ∈ range n, x ^ j * evq (f j) y
  | 0 => by simp [ev2q, pv]
  | n + 1 => by
    have h := ev2q_rows f x y n
    unfold ev2q at h ⊢
    rw [List.range_succ, List.map_append, List.map_singleton, pv_append_single, h, sum_range_succ,
      List.length_map, List.length_range]

theorem evq_lin (b c : ℚ) (x : ℝ) : evq [b, c] x = b + c * x := by
  simp only [evq_cons, evq_nil]; ring

theorem evq_rowBase (j : ℕ) (B : ℝ) : evq (rowBase j) B = 2 ^ j * (2 + B) ^ (42 - j) := by
  unfold rowBase; rw [evq_smul, evq_pow, evq_lin]; push_cast; ring

theorem evq_g1row (P : List ℚ) (j : ℕ) (B : ℝ) : evq (g1row P j) B =
    ((1179 / 100 - 8) / 8 * (cQ j : ℝ)) * (2 ^ j * (2 + B) ^ (42 - j)) * (B ^ 2 * evq P B - B ^
        j) := by
  unfold g1row
  rw [evq_smul, evq_mul, evq_rowBase, evq_add, evq_mul, evq_smul, evq_pow, evq_lin]
  simp only [evq_cons, evq_nil]; push_cast; ring

theorem evq_g2row {j : ℕ} (hj : j < 43) (B : ℝ) : evq (g2row j) B =
    6 * (1179 / 100) * (2 ^ j * (2 + B) ^ (42 - j)) *
      (B ^ j * ∑ i ∈ range (43 - j), (alphaQ i j : ℝ) * (1 - B ^ i)) := by
  unfold g2row
  rw [evq_smul, evq_mul, evq_rowBase, evq_mul, evq_pow, evq_lin, evq_accQ]
  have hr : 42 - j + 1 = 43 - j := by omega
  rw [hr]
  have hterm : ∀ i ∈ range (43 - j),
      evq (if 1 ≤ i then smulQ (alphaQ i j) (addQ [1] (smulQ (-1) (powQ [0, 1] i))) else []) B =
        (alphaQ i j : ℝ) * (1 - B ^ i) := by
    intro i _
    split_ifs with h
    · rw [evq_smul, evq_add, evq_smul, evq_pow,
        evq_lin]; simp only [evq_cons, evq_nil]; push_cast; ring
    · have : i = 0 := by omega
      subst this; simp [evq_nil]
  rw [sum_congr rfl hterm]
  push_cast; ring

theorem eG0 (x B : ℝ) : ev2q q4G0 x B = -((2 + B) ^ 42 * ((1 - B) * eps2Q)) := by
  unfold q4G0 ev2q
  simp only [pv]
  rw [evq_smul, evq_mul, evq_pow, evq_lin, evq_lin]
  push_cast; ring

theorem eG1 (P' : List ℚ) (B y : ℝ) :
    1 / π * ev2q (q4G1 P') ((2 + B) * y / 2) B = (2 + B) ^ 42 *
      ((Acst - 8) / (8 * π) * ∑ j ∈ range 43, cR j * (B ^ 2 * evq P' B * y ^ j - (B * y) ^ j)) := by
  unfold q4G1
  rw [ev2q_rows, mul_sum, mul_sum, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  have hx : ((2 + B) * y / 2) ^ j * 2 ^ j = (2 + B) ^ j * y ^ j := by
    rw [← mul_pow, div_mul_cancel₀ _ (two_ne_zero), mul_pow]
  have hp : (2 + B) ^ j * (2 + B) ^ (42 - j) = (2 + B) ^ 42 := by rw [← pow_add]; congr 1; omega
  rw [evq_g1row, cQ_eq, Acst_val]
  linear_combination (1 / π * ((1179 / 100 - 8) / 8 * cR j) * (2 + B) ^ (42 - j) *
      (B ^ 2 * evq P' B - B ^ j)) * hx
    + ((1179 / 100 - 8) / (8 * π) * (cR j * (B ^ 2 * evq P' B * y ^ j - (B * y) ^ j))) * hp

theorem eG2 (B y : ℝ) :
    1 / π ^ 2 * ev2q q4G2 ((2 + B) * y / 2) B = (2 + B) ^ 42 *
      (6 * Acst / π ^ 2 * ∑ j ∈ range 43, (B * y) ^ j * ∑ i ∈ range (43 - j),
          (alphaQ i j : ℝ) * (1 - B ^ i)) := by
  unfold q4G2
  rw [ev2q_rows, mul_sum, mul_sum, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  have hx : ((2 + B) * y / 2) ^ j * 2 ^ j = (2 + B) ^ j * y ^ j := by
    rw [← mul_pow, div_mul_cancel₀ _ (two_ne_zero), mul_pow]
  have hp : (2 + B) ^ j * (2 + B) ^ (42 - j) = (2 + B) ^ 42 := by rw [← pow_add]; congr 1; omega
  rw [evq_g2row hj, Acst_val]
  linear_combination (1 / π ^ 2 * (6 * (1179 / 100)) * (2 + B) ^ (42 - j) *
      (B ^ j * ∑ i ∈ range (43 - j), (alphaQ i j : ℝ) * (1 - B ^ i))) * hx
    + (6 * (1179 / 100) / π ^ 2 * ((B * y) ^ j * ∑ i ∈ range (43 - j),
        (alphaQ i j : ℝ) * (1 - B ^ i))) * hp

end D4Packing.Scalar
