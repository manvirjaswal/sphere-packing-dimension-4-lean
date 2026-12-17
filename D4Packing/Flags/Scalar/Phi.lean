/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib.Analysis.Analytic.Binomial
import D4Packing.Flags.Scalar.Jint

/-!
# The series of `F` at `a = 0`

At `a = 0` (so `h = 1`, `w(1) = 1` and `t² = 1 − z`) the integrand of `F` in (2.1) is a function of
`z` alone: `Φ(z) = 1 − (6A/π²) ω(z) + ((A−8)/(8π)) θ(z)` with `ω(z) = ∫₀¹ λ²/(1+λ²(1−z))² dλ` and
`θ(z) = (1−z)^(−3/2)`. This file gives the power series of `ω` and `θ`, from which
`Φ(z) = 1 + Σ qₙ zⁿ` with `qₙ = ((A−8)/(8π)) cₙ − (6A/π²)(n+1) Jₙ` and `cₙ = Π_{k<n} (3/2+k)/(k+1)`,
the series (A.3) of Appendix A.1.
-/

namespace D4Packing.Scalar

open intervalIntegral Real Finset

theorem hasSum_succ_mul_geom {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * r ^ n) (1 / (1 - r) ^ 2) := by
  have a := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := r)
    (by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)
  have b := hasSum_geometric_of_lt_one h0 h1
  have c := a.add b
  have hne : (1 - r) ≠ 0 := by linarith
  convert c using 1
  · funext n; ring
  · field_simp; ring

/-- `ω(z) = ∫₀¹ λ²/(1+λ²(1−z))² dλ`, the `λ`-integral of (2.1) at `h = 1`, `t² = 1 − z`. -/
noncomputable def omg (z : ℝ) : ℝ := ∫ l in (0 : ℝ)..1, l ^ 2 / (1 + l ^ 2 * (1 - z)) ^ 2

/-- The terms `(n+1) zⁿ λ^(2n+2)/(1+λ²)^(n+2)` of the series of the integrand of `ω`. -/
noncomputable def omgTerm (z : ℝ) (n : ℕ) (l : ℝ) : ℝ :=
  ((n : ℝ) + 1) * z ^ n * (l ^ (2 * n + 2) / (1 + l ^ 2) ^ (n + 2))

theorem omg_pointwise {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 2) (l : ℝ) (hl : l ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun n => omgTerm z n l) (l ^ 2 / (1 + l ^ 2 * (1 - z)) ^ 2) := by
  have hp := one_add_sq_pos l
  set r := l ^ 2 * z / (1 + l ^ 2) with hr
  have hl2 : l ^ 2 ≤ 1 := by nlinarith [hl.1, hl.2]
  have r0 : 0 ≤ r := by positivity
  have r1 : r < 1 := by
    rw [hr, div_lt_one hp]; nlinarith [sq_nonneg l]
  have h := (hasSum_succ_mul_geom r0 r1).mul_left (l ^ 2 / (1 + l ^ 2) ^ 2)
  convert h using 1
  · funext n
    unfold omgTerm
    rw [hr, div_pow, mul_pow]
    field_simp
    ring
  · have hne : (1 + l ^ 2 * (1 - z)) ≠ 0 := by nlinarith [sq_nonneg l]
    have h1r : 1 - r = (1 + l ^ 2 * (1 - z)) / (1 + l ^ 2) := by
      rw [hr]; field_simp; ring
    rw [h1r]
    field_simp

theorem omgTerm_cont (z : ℝ) (n : ℕ) : Continuous (omgTerm z n) := by
  unfold omgTerm
  exact continuous_const.mul (continuous_pow _ |>.div (by fun_prop)
    (fun x => (pow_pos (one_add_sq_pos x) _).ne'))

theorem omgTerm_nonneg {z : ℝ} (hz0 : 0 ≤ z) (n : ℕ) (l : ℝ) : 0 ≤ omgTerm z n l := by
  unfold omgTerm
  have := one_add_sq_pos l
  have e : l ^ (2 * n + 2) = (l ^ 2) ^ (n + 1) := by rw [← pow_mul]; ring_nf
  rw [e]
  positivity

theorem integral_omgTerm (z : ℝ) (n : ℕ) :
    ∫ l in (0 : ℝ)..1, omgTerm z n l = ((n : ℝ) + 1) * z ^ n * Jint n := by
  unfold omgTerm Jint
  rw [integral_const_mul]

/-- The series `ω(z) = Σ (n+1) Jₙ zⁿ` for `0 ≤ z < 2`, by dominated convergence. -/
theorem hasSum_omg {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 2) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * z ^ n * Jint n) (omg z) := by
  have hden : ∀ l : ℝ, (1 + l ^ 2 * (1 - z)) ^ 2 ≠ 0 ∨ True := fun _ => Or.inr trivial
  have key := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := MeasureTheory.volume)
    (a := 0) (b := 1) (F := fun n l => omgTerm z n l) (f := fun l =>
        l ^ 2 / (1 + l ^ 2 * (1 - z)) ^ 2)
    (fun n l => omgTerm z n l)
    (fun n => (omgTerm_cont z n).aestronglyMeasurable)
    (fun n => Filter.Eventually.of_forall fun l _ => le_of_eq (by
      rw [Real.norm_eq_abs, abs_of_nonneg (omgTerm_nonneg hz0 n l)]))
    (Filter.Eventually.of_forall fun l hl => by
      rw [Set.uIoc_of_le zero_le_one] at hl
      exact (omg_pointwise hz0 hz1 l ⟨hl.1.le, hl.2⟩).summable)
    (by
      have : ∀ l ∈ Set.uIcc (0 : ℝ) 1, (∑' n,
          omgTerm z n l) = l ^ 2 / (1 + l ^ 2 * (1 - z)) ^ 2 := by
        intro l hl
        rw [Set.uIcc_of_le zero_le_one] at hl
        exact (omg_pointwise hz0 hz1 l hl).tsum_eq
      have hcont : IntervalIntegrable (fun l : ℝ =>
          l ^ 2 / (1 + l ^ 2 * (1 - z)) ^ 2) MeasureTheory.volume 0 1 := by
        apply ContinuousOn.intervalIntegrable
        apply ContinuousOn.div (by fun_prop) (by fun_prop)
        intro l hl
        rw [Set.uIcc_of_le zero_le_one] at hl
        have : l ^ 2 ≤ 1 := by nlinarith [hl.1, hl.2]
        have : 0 < 1 + l ^ 2 * (1 - z) := by nlinarith [sq_nonneg l]
        positivity
      exact hcont.congr (fun l hl => by
        rw [Set.uIoc_of_le zero_le_one] at hl
        exact (omg_pointwise hz0 hz1 l ⟨hl.1.le, hl.2⟩).tsum_eq.symm))
    (Filter.Eventually.of_forall fun l hl => by
      rw [Set.uIoc_of_le zero_le_one] at hl
      exact omg_pointwise hz0 hz1 l ⟨hl.1.le, hl.2⟩)
  simp only [integral_omgTerm] at key
  exact key

/-! ## The binomial series of `(1 − z)^(−3/2)` -/

/-- `cₙ = Π_{k<n} (3/2+k)/(k+1) = (2n+1) C(2n,n)/4ⁿ`, the coefficients of `(1 − z)^(−3/2)`. -/
noncomputable def cR (n : ℕ) : ℝ := ∏ k ∈ range n, ((3 / 2 + (k : ℝ)) / ((k : ℝ) + 1))

/-- The binomial coefficient of the series of `(1 − z)^(−3/2)` is `cₙ`. -/
theorem choose_eq_cR (n : ℕ) : Ring.choose ((3 / 2 : ℝ) + n - 1) n = cR n := by
  rw [Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval]
  have e : (3 / 2 : ℝ) + n - 1 - n + 1 = 3 / 2 := by ring
  rw [e, smul_eq_mul]
  clear e
  induction n with
  | zero => simp [cR]
  | succ n ih =>
    rw [ascPochhammer_succ_eval, cR, prod_range_succ, ← cR, ← ih, Nat.factorial_succ]
    push_cast
    have : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp

/-- `θ(z) = (1 − z)^(−3/2)`, the value of `t⁻³` at `t² = 1 − z`. -/
noncomputable def tht (z : ℝ) : ℝ := 1 / (1 - z) ^ (3 / 2 : ℝ)

/-- The series `θ(z) = Σ cₙ zⁿ` for `0 ≤ z < 1`. -/
theorem hasSum_tht {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) : HasSum (fun n =>
    cR n * z ^ n) (tht z) := by
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (3 / 2 : ℝ)).hasSum
    (y := z) (by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
      simp only [Real.norm_eq_abs, abs_of_nonneg hz0]
      exact_mod_cast (ENNReal.ofReal_lt_one.mpr hz1))
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add, choose_eq_cR] at h
  exact h

end D4Packing.Scalar
