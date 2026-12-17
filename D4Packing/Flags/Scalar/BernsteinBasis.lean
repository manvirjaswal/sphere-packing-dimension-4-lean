/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib.Data.List.GetD
import D4Packing.Flags.Scalar.IntegralTestValues

/-!
# The change to the unnormalized Bernstein basis

`change n` turns the monomial coefficients of a polynomial of degree at most `n` into its
coefficients in the basis `tⁱ(1−t)ⁿ⁻ⁱ` (`change_eval`). It is the change of basis by which the test
of (2.5) writes the cleared polynomial in Bernstein form in each of `η`, `ξ` and `B`.
-/

namespace D4Packing.Scalar.Dep

open Finset

theorem bin_choose (n k : ℕ) : bin n k = n.choose k := by
  induction k with
  | zero => simp [bin]
  | succ k ih =>
    unfold bin at ih ⊢
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil]
    exact Nat.div_eq_of_eq_mul_left (Nat.succ_pos k) (Nat.choose_succ_right_eq n k).symm

theorem coef_change (n : ℕ) (v : List ℤ) (i : ℕ) (hi : i ≤ n) :
    coef (change n v) i = ∑ j ∈ range (i + 1), ((n - j).choose (i - j) : ℤ) * coef v j := by
  unfold change coef
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range, lsum_range]
  simp only [bin_choose]

/-- `change n` is a change of basis: for a polynomial `v` of degree at most `n`,
`Σᵢ (change n v)ᵢ tⁱ(1−t)ⁿ⁻ⁱ = v(t)`. -/
theorem change_eval (n : ℕ) (v : List ℤ) (hv : v.length ≤ n + 1) (t : ℝ) :
    ∑ i ∈ range (n + 1), (coef (change n v) i : ℝ) * t ^ i * (1 - t) ^ (n - i) = evZ v t := by
  have hcoef : ∀ i ∈ range (n + 1), (coef (change n v) i : ℝ) * t ^ i * (1 - t) ^ (n - i) =
      ∑ j ∈ range (i + 1), ((n - j).choose
          (i - j) : ℝ) * (coef v j : ℝ) * t ^ i * (1 - t) ^ (n - i) := by
    intro i hi
    rw [coef_change n v i (by simp at hi; omega)]
    push_cast
    rw [sum_mul, sum_mul]
  rw [sum_congr rfl hcoef]
  set f : ℕ → ℕ → ℝ := fun j m => ((n - j).choose m : ℝ) * (coef v j :
      ℝ) * t ^ (j + m) * (1 - t) ^ (n - (j + m))
    with hf
  calc ∑ i ∈ range (n + 1), ∑ j ∈ range (i + 1),
        ((n - j).choose (i - j) : ℝ) * (coef v j : ℝ) * t ^ i * (1 - t) ^ (n - i)
      = ∑ i ∈ range (n + 1), ∑ j ∈ range (i + 1), f j (i - j) := by
        apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j hj
        simp only [mem_range] at hj
        simp only [hf]; rw [show j + (i - j) = i by omega]
    _ = ∑ j ∈ range (n + 1), ∑ m ∈ range (n + 1 - j), f j m := sum_range_diag_flip (n + 1) f
    _ = ∑ j ∈ range (n + 1), (coef v j : ℝ) * t ^ j := by
        apply sum_congr rfl; intro j hj
        simp only [mem_range] at hj
        have hb := add_pow t (1 - t) (n - j)
        rw [show t + (1 - t) = 1 by ring, one_pow] at hb
        rw [show n + 1 - j = (n - j) + 1 by omega]
        calc ∑ m ∈ range (n - j + 1), f j m
            = (coef v j :
                ℝ) * t ^ j * ∑ m ∈ range (n - j + 1), t ^ m * (1 - t) ^ (n - j -
                m) * ((n - j).choose m : ℝ) := by
              rw [mul_sum]; apply sum_congr rfl; intro m hm
              simp only [mem_range] at hm
              simp only [hf]; rw [show n - (j + m) = n - j - m by omega, pow_add]; ring
          _ = (coef v j : ℝ) * t ^ j := by rw [← hb, mul_one]
    _ = evZ v t := by
        rw [evZ_eq_sum]
        symm
        apply sum_subset (by intro k hk; simp only [mem_range] at hk ⊢; omega)
        intro k hk hk'
        simp only [mem_range, not_lt] at hk hk'
        have : coef v k = 0 := by unfold coef; exact List.getD_eq_default _ _ hk'
        rw [this]; simp

end D4Packing.Scalar.Dep
