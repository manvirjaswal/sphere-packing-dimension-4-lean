/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import D4Packing.StatementDefs

/-!
# The integrals `J_j` in closed form

The integrals `K₀(k) = ∫₀¹ (1 + x²)^(-k) dx` and `J_j = ∫₀¹ x^(2j+2) (1 + x²)^(-j-2) dx` in the
closed form `a + b π` with rational `a, b`, from `K₀(0) = 1`, `K₀(1) = π/4`,
`2k K₀(k+1) = 2^(-k) + (2k - 1) K₀(k)` (integration by parts) and
`x^(2j+2) = ((1 + x²) - 1)^(j+1)`; the rational parts are computed by structural recursion. As in
the proof of Lemma A.1, `Σᵢ α_ij = (6A/π²)(j+1) J_j`, so that `q_j = Z_j − (6A/π²)(j+1) J_j`.
-/

namespace D4Packing.Scalar

open intervalIntegral Real Finset

/-- `K₀(k) = ∫₀¹ (1 + x²)^(-k) dx`. -/
noncomputable def K0 (k : ℕ) : ℝ := ∫ x in (0 : ℝ)..1, 1 / (1 + x ^ 2) ^ k

theorem K0_zero : K0 0 = 1 := by simp [K0]

theorem K0_one : K0 1 = π / 4 := by
  unfold K0
  simp only [pow_one]
  rw [integral_one_div_one_add_sq]
  simp [arctan_one]

theorem one_add_sq_pos (x : ℝ) : 0 < 1 + x ^ 2 := by positivity

theorem K0_succ (m : ℕ) :
    2 * ((m : ℝ) + 1) * K0 (m + 2) = 1 / 2 ^ (m + 1) + (2 * (m : ℝ) + 1) * K0 (m + 1) := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x => x / (1 + x ^ 2) ^ (m + 1))
      (-(2 * (m : ℝ) + 1) * (1 / (1 + x ^ 2) ^ (m + 1)) + 2 * ((m : ℝ) + 1) *
          (1 / (1 + x ^ 2) ^ (m + 2))) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => (1 + x ^ 2) ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * (1 + x ^ 2) ^ m * (2 * x)) x := by
      have := ((hasDerivAt_pow 2 x).const_add 1).pow (m + 1)
      convert this using 1
      simp only [Nat.add_sub_cancel, Nat.cast_ofNat]
      norm_num
    have h2 := (hasDerivAt_id' x).div h1 (pow_pos (one_add_sq_pos x) _).ne'
    convert h2 using 1
    have hp' : (1 + x ^ 2) ≠ 0 := (one_add_sq_pos x).ne'
    have ha : (1 + x ^ 2) ^ m ≠ 0 := pow_ne_zero _ hp'
    rw [pow_succ (1 + x ^ 2) (m + 1), pow_succ (1 + x ^ 2) m]
    generalize (1 + x ^ 2) ^ m = a at ha ⊢
    field_simp
    push_cast
    ring
  have hc : ∀ k : ℕ, Continuous fun x : ℝ => 1 / (1 + x ^ 2) ^ k := fun k =>
    continuous_const.div (by fun_prop) (fun x => (pow_pos (one_add_sq_pos x) _).ne')
  have hint : IntervalIntegrable (fun x : ℝ => -(2 * (m : ℝ) + 1) * (1 / (1 + x ^ 2) ^ (m + 1)) +
      2 * ((m : ℝ) + 1) * (1 / (1 + x ^ 2) ^ (m + 2))) MeasureTheory.volume 0 1 :=
    ((continuous_const.mul (hc _)).add (continuous_const.mul (hc _))).intervalIntegrable _ _
  have i1 : IntervalIntegrable (fun x : ℝ => -(2 * (m : ℝ) + 1) * (1 / (1 + x ^ 2) ^ (m + 1)))
      MeasureTheory.volume 0 1 := (continuous_const.mul (hc _)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x : ℝ => 2 * ((m : ℝ) + 1) * (1 / (1 + x ^ 2) ^ (m + 2)))
      MeasureTheory.volume 0 1 := (continuous_const.mul (hc _)).intervalIntegrable _ _
  have := integral_eq_sub_of_hasDerivAt hd hint
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul] at this
  unfold K0
  norm_num at this
  simp only [one_div] at this ⊢
  linarith

/-- The rational pair `(a, b)` with `K₀(k) = a + b π`. -/
def K0q : ℕ → ℚ × ℚ
  | 0 => (1, 0)
  | 1 => (0, 1 / 4)
  | m + 2 => match K0q (m + 1) with
    | (a, b) => (((2 * m + 1) * a + 1 / 2 ^ (m + 1)) / (2 * (m + 1)),
        (2 * m + 1) * b / (2 * (m + 1)))

theorem K0_eq : ∀ k : ℕ, K0 k = ((K0q k).1 : ℝ) + ((K0q k).2 : ℝ) * π
  | 0 => by simp [K0q, K0_zero]
  | 1 => by simp [K0q, K0_one]; ring
  | m + 2 => by
    have ih := K0_eq (m + 1)
    have hs := K0_succ m
    rcases hq : K0q (m + 1) with ⟨a, b⟩
    have e : K0q (m + 2) = (((2 * m + 1) * a + 1 / 2 ^ (m + 1)) / (2 * (m + 1)),
        (2 * m + 1) * b / (2 * (m + 1))) := by
      simp only [K0q, hq]
    rw [e]
    rw [hq] at ih
    have h2 : (2 * ((m : ℝ) + 1)) ≠ 0 := by positivity
    calc K0 (m + 2) = (2 * ((m : ℝ) + 1))⁻¹ * (2 * ((m : ℝ) + 1) * K0 (m + 2)) := by
          field_simp
      _ = _ := by
          rw [hs, ih]
          push_cast
          field_simp
          ring

/-- `J_j = ∫₀¹ x^(2j+2) (1 + x²)^(-j-2) dx`. -/
noncomputable def Jint (j : ℕ) : ℝ := ∫ x in (0 : ℝ)..1, x ^ (2 * j + 2) / (1 + x ^ 2) ^ (j + 2)

/-- The term `C(j+1, i) (−1)^(j+1−i) K₀(j+2−i)` of `J_j`, from `x^(2j+2) = ((1 + x²) − 1)^(j+1)`. -/
noncomputable def Jterm (j i : ℕ) : ℝ := ((j + 1).choose i :
    ℝ) * (-1) ^ (j + 1 - i) * K0 (j + 2 - i)

theorem Jint_eq_sum (j : ℕ) : Jint j = ∑ i ∈ range (j + 2), Jterm j i := by
  have key : ∀ x : ℝ, x ^ (2 * j + 2) / (1 + x ^ 2) ^ (j + 2) =
      ∑ i ∈ range (j + 2), ((j + 1).choose i : ℝ) * (-1) ^ (j + 1 - i) * (1 / (1 + x ^ 2) ^
          (j + 2 - i)) := by
    intro x
    have hp := (one_add_sq_pos x).ne'
    have e1 : x ^ (2 * j + 2) = ((1 + x ^ 2) + (-1)) ^ (j + 1) := by ring
    rw [e1, add_pow, sum_div]
    apply sum_congr rfl
    intro i hi
    have hi' : i ≤ j + 2 := by simp at hi; omega
    have e2 : (1 + x ^ 2) ^ (j + 2) = (1 + x ^ 2) ^ i * (1 + x ^ 2) ^ (j + 2 - i) := by
      rw [← pow_add]; congr 1; omega
    rw [e2]
    field_simp
  unfold Jint
  simp_rw [key]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro i _
    rw [integral_const_mul]
    rfl
  · intro i _
    exact (continuous_const.mul (continuous_const.div (by fun_prop)
      (fun x => (pow_pos (one_add_sq_pos x) _).ne'))).intervalIntegrable _ _

/-- The rational pair `(a, b)` with `Jterm j i = a + b π`. -/
def Jtq (j i : ℕ) : ℚ × ℚ :=
  (((j + 1).choose i : ℚ) * (-1) ^ (j + 1 - i) * (K0q (j + 2 - i)).1,
   ((j + 1).choose i : ℚ) * (-1) ^ (j + 1 - i) * (K0q (j + 2 - i)).2)

/-- The rational pair of the partial sum `Σ_{i ≤ n} Jterm j i`. -/
def Jacc (j : ℕ) : ℕ → ℚ × ℚ
  | 0 => Jtq j 0
  | n + 1 => match Jacc j n, Jtq j (n + 1) with
    | (a, b), (c, d) => (a + c, b + d)

/-- The rational pair `(a, b)` with `J_j = a + b π` (`Jint_eq`). -/
def Jq (j : ℕ) : ℚ × ℚ := Jacc j (j + 1)

theorem Jacc_eq (j : ℕ) : ∀ n : ℕ,
    ((Jacc j n).1 : ℝ) + ((Jacc j n).2 : ℝ) * π = ∑ i ∈ range (n + 1), Jterm j i
  | 0 => by
    simp only [Jacc, Jtq, Jterm, zero_add, range_one, sum_singleton, K0_eq]
    push_cast; ring
  | n + 1 => by
    rw [sum_range_succ, ← Jacc_eq j n]
    rcases h1 : Jacc j n with ⟨a, b⟩
    rcases h2 : Jtq j (n + 1) with ⟨c, d⟩
    have e : Jacc j (n + 1) = (a + c, b + d) := by simp only [Jacc, h1, h2]
    rw [e]
    have hc : Jterm j (n + 1) = (c : ℝ) + (d : ℝ) * π := by
      have := congrArg Prod.fst h2
      have := congrArg Prod.snd h2
      simp only [Jtq] at *
      unfold Jterm
      rw [K0_eq]
      subst_vars
      push_cast; ring
    simp only
    rw [hc]; push_cast; ring

theorem Jint_eq (j : ℕ) : Jint j = ((Jq j).1 : ℝ) + ((Jq j).2 : ℝ) * π := by
  rw [Jint_eq_sum, Jq, Jacc_eq]

end D4Packing.Scalar
