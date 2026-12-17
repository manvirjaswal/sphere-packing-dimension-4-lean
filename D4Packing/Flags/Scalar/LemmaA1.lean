/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib.Analysis.Real.Pi.Bounds
import D4Packing.Flags.Scalar.Phi
import D4Packing.Cells.Flags.Defs

/-!
# The coefficients `qₙ` of (A.3) and Lemma A.1

The coefficients `qₙ` of the series `Φ(z) = 1 + Σ qₙ zⁿ` of (A.3), the bound `qₙ ≥ 0` for
`n > ν = 42` of Lemma A.1, rational lower and upper bounds `qLo n ≤ qₙ ≤ qHi n` for `n ≤ 42` (from
`Jₙ = aₙ + bₙπ` and `π` to twenty decimals), and the truncation of a difference `Φ(z₁) − Φ(z₀)` from
below.
-/

namespace D4Packing.Scalar

open intervalIntegral Real Finset D4Packing.CellBounds D4Packing.PackingBounds

/-- `qₙ = ((A−8)/(8π)) cₙ − (6A/π²)(n+1) Jₙ`, the coefficient `q_j` of (A.3). -/
noncomputable def qR (n :
    ℕ) : ℝ := (Acst - 8) / (8 * π) * cR n - 6 * Acst / π ^ 2 * ((n : ℝ) + 1) * Jint n

/-- `Φ(z) = 1 − (6A/π²) ω(z) + ((A−8)/(8π)) θ(z)`, so that `F(0, b, c, d) = 𝔼 Φ(z)`. -/
noncomputable def Phi (z : ℝ) : ℝ := 1 - 6 * Acst / π ^ 2 * omg z + (Acst - 8) / (8 * π) * tht z

/-- The series (A.3): `Φ(z) − 1 = Σ qₙ zⁿ` for `0 ≤ z < 1`. -/
theorem hasSum_Phi {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun n => qR n * z ^ n) (Phi z - 1) := by
  have h := ((hasSum_tht hz0 hz1).mul_left ((Acst - 8) / (8 * π))).sub
    ((hasSum_omg hz0 (by linarith)).mul_left (6 * Acst / π ^ 2))
  convert h using 1
  · funext n; unfold qR; ring
  · unfold Phi; ring

theorem hasSum_Phi_diff {z0 z1 : ℝ} (h0 : 0 ≤ z0) (h01 : z0 ≤ z1) (h1 : z1 < 1) :
    HasSum (fun n => qR n * (z1 ^ n - z0 ^ n)) (Phi z1 - Phi z0) := by
  have h := (hasSum_Phi (h0.trans h01) h1).sub (hasSum_Phi h0 (h01.trans_lt h1))
  convert h using 1
  · funext n; ring
  · ring

/-- For `0 ≤ z₀ ≤ z₁ < 1`, `Φ(z₁) − Φ(z₀)` is at least its truncation after the term `N` with lower
bounds `ql n` in place of `qₙ`, when the later coefficients are nonnegative. -/
theorem Phi_diff_ge {z0 z1 : ℝ} (h0 : 0 ≤ z0) (h01 : z0 ≤ z1) (h1 : z1 < 1) (N : ℕ) (ql : ℕ → ℝ)
    (hql : ∀ n ≤ N, ql n ≤ qR n) (htail : ∀ n, N < n → 0 ≤ qR n) :
    ∑ n ∈ range (N + 1), ql n * (z1 ^ n - z0 ^ n) ≤ Phi z1 - Phi z0 := by
  have hd : ∀ n : ℕ, 0 ≤ z1 ^ n - z0 ^ n := fun n => sub_nonneg.mpr (pow_le_pow_left₀ h0 h01 n)
  calc ∑ n ∈ range (N + 1), ql n * (z1 ^ n - z0 ^ n)
      ≤ ∑ n ∈ range (N + 1), qR n * (z1 ^ n - z0 ^ n) := by
        apply sum_le_sum
        intro n hn
        exact mul_le_mul_of_nonneg_right (hql n (by simp at hn; omega)) (hd n)
    _ ≤ Phi z1 - Phi z0 := by
        apply sum_le_hasSum _ _ (hasSum_Phi_diff h0 h01 h1)
        intro n hn
        simp at hn
        exact mul_nonneg (htail n (by omega)) (hd n)

/-! ## Lemma A.1: `qₙ ≥ 0` for `n ≥ 43` -/

theorem cR_ge_one (n : ℕ) : 1 ≤ cR n := by
  induction n with
  | zero => simp [cR]
  | succ n ih =>
    rw [cR, prod_range_succ, ← cR]
    have : 1 ≤ (3 / 2 + (n : ℝ)) / ((n : ℝ) + 1) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    nlinarith

/-- `Jₙ ≤ 2⁻ⁿ/3`, from `λ²/(1+λ²) ≤ 1/2`, as in the proof of Lemma A.1. -/
theorem Jint_le (n : ℕ) : Jint n ≤ (1 / 2) ^ n / 3 := by
  have hb : ∀ x ∈ Set.Icc (0 :
      ℝ) 1, x ^ (2 * n + 2) / (1 + x ^ 2) ^ (n + 2) ≤ (1 / 2) ^ n * x ^ 2 := by
    intro x hx
    have hp := one_add_sq_pos x
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    have hr : x ^ 2 / (1 + x ^ 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ hp]; linarith
    have hr0 : 0 ≤ x ^ 2 / (1 + x ^ 2) := by positivity
    have e : x ^ (2 * n + 2) / (1 + x ^ 2) ^ (n + 2) =
        (x ^ 2 / (1 + x ^ 2)) ^ n * (x ^ 2 / (1 + x ^ 2) ^ 2) := by
      rw [div_pow, ← pow_mul]; field_simp; ring
    rw [e]
    apply mul_le_mul (pow_le_pow_left₀ hr0 hr n) _ (by positivity) (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have h1 : (1 : ℝ) ≤ (1 + x ^ 2) ^ 2 := by nlinarith [sq_nonneg x]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg x)]
  unfold Jint
  calc ∫ x in (0 : ℝ)..1, x ^ (2 * n + 2) / (1 + x ^ 2) ^ (n + 2)
      ≤ ∫ x in (0 : ℝ)..1, (1 / 2) ^ n * x ^ 2 := by
        apply integral_mono_on zero_le_one
        · exact (continuous_pow _ |>.div (by fun_prop)
            (fun x => (pow_pos (one_add_sq_pos x) _).ne')).intervalIntegrable _ _
        · exact (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
        · exact hb
    _ = (1 / 2) ^ n / 3 := by
        rw [integral_const_mul, integral_pow]; norm_num; ring

theorem succ_div_two_pow (n : ℕ) (hn : 10 ≤ n) : ((n : ℝ) + 1) * (1 / 2) ^ n ≤ 1 / 32 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    push_cast
    have : ((n : ℝ) + 1 + 1) * (1 / 2) ^ (n + 1) ≤ ((n : ℝ) + 1) * (1 / 2) ^ n := by
      rw [pow_succ]
      have : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
      nlinarith
    linarith

/-- **Lemma A.1**, the bound `0 ≤ q_j` for `j > ν = 42`. -/
theorem qR_nonneg (n : ℕ) (hn : 43 ≤ n) : 0 ≤ qR n := by
  unfold qR
  have hpi := pi_gt_three
  have hA : Acst = 1179 / 100 := rfl
  have hJ := Jint_le n
  have hc := cR_ge_one n
  have ht := succ_div_two_pow n (by omega)
  have hJ0 : 0 ≤ Jint n := by
    unfold Jint
    apply integral_nonneg zero_le_one
    intro x _
    have := one_add_sq_pos x
    have e : x ^ (2 * n + 2) = (x ^ 2) ^ (n + 1) := by rw [← pow_mul]; ring_nf
    rw [e]; positivity
  have hpos : 0 < π := pi_pos
  rw [hA]
  have h1 : (1179 / 100 - 8) / (8 * π) * 1 ≤ (1179 / 100 - 8) / (8 * π) * cR n :=
    mul_le_mul_of_nonneg_left hc (by positivity)
  have h2 : 6 * (1179 / 100) / π ^ 2 * ((n : ℝ) + 1) * Jint n ≤
      6 * (1179 / 100) / π ^ 2 * ((n : ℝ) + 1) * ((1 / 2) ^ n / 3) :=
    mul_le_mul_of_nonneg_left hJ (by positivity)
  have h3 : 6 * (1179 / 100) / π ^ 2 * ((n : ℝ) + 1) * ((1 / 2) ^ n / 3) ≤
      6 * (1179 / 100) / π ^ 2 * (1 / 96) := by
    have : ((n : ℝ) + 1) * ((1 / 2) ^ n / 3) ≤ 1 / 96 := by nlinarith
    calc 6 * (1179 / 100) / π ^ 2 * ((n : ℝ) + 1) * ((1 / 2) ^ n / 3)
        = 6 * (1179 / 100) / π ^ 2 * (((n : ℝ) + 1) * ((1 / 2) ^ n / 3)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  have h4 : 6 * (1179 / 100) / π ^ 2 * (1 / 96) ≤ (1179 / 100 - 8) / (8 * π) * 1 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

/-! ## Rational bounds for `qₙ`, `n ≤ 42` -/

/-- `cₙ` as a rational number, by its recursion. -/
def cQ : ℕ → ℚ
  | 0 => 1
  | n + 1 => cQ n * ((3 / 2 + n) / (n + 1))

theorem cQ_eq (n : ℕ) : (cQ n : ℝ) = cR n := by
  induction n with
  | zero => simp [cQ, cR]
  | succ n ih => rw [cQ, cR, prod_range_succ, ← cR, ← ih]; push_cast; ring

/-- A lower bound of `π` to twenty decimals. -/
def piLo : ℚ := 314159265358979323846 / 10 ^ 20
/-- An upper bound of `π` to twenty decimals, `piLo + 10⁻²⁰`. -/
def piHi : ℚ := 314159265358979323847 / 10 ^ 20

theorem piLo_lt : (piLo : ℝ) < π := by
  have := pi_gt_d20; unfold piLo; push_cast; norm_num at this ⊢; linarith
theorem lt_piHi : π < (piHi : ℝ) := by
  have := pi_lt_d20; unfold piHi; push_cast; norm_num at this ⊢; linarith

/-- A rational lower bound of `X/π`, with `piHi` or `piLo` chosen by the sign of `X`. -/
def loPi (X : ℚ) : ℚ := if 0 ≤ X then X / piHi else X / piLo
/-- A rational upper bound of `X/π`, with `piLo` or `piHi` chosen by the sign of `X`. -/
def hiPi (X : ℚ) : ℚ := if 0 ≤ X then X / piLo else X / piHi
/-- A rational lower bound of `X/π²`, with `piHi` or `piLo` chosen by the sign of `X`. -/
def loPi2 (X : ℚ) : ℚ := if 0 ≤ X then X / piHi ^ 2 else X / piLo ^ 2
/-- A rational upper bound of `X/π²`, with `piLo` or `piHi` chosen by the sign of `X`. -/
def hiPi2 (X : ℚ) : ℚ := if 0 ≤ X then X / piLo ^ 2 else X / piHi ^ 2

theorem piLo_pos : (0 : ℝ) < piLo := by unfold piLo; norm_num

theorem div_mono_aux {X b c : ℝ} (hb : 0 < b) (hbc : b ≤ c) :
    (X ≤ 0 → X / b ≤ X / c) ∧ (0 ≤ X → X / c ≤ X / b) := by
  have hc : 0 < c := hb.trans_le hbc
  constructor
  · intro hX; rw [div_le_div_iff₀ hb hc]; nlinarith
  · intro hX; rw [div_le_div_iff₀ hc hb]; nlinarith

theorem loPi_le (X : ℚ) : (loPi X : ℝ) ≤ X / π := by
  have h1 := piLo_lt; have h2 := lt_piHi; have h0 := piLo_pos
  unfold loPi
  split_ifs with hX
  · have hX' : (0 : ℝ) ≤ X := by exact_mod_cast hX
    push_cast; exact (div_mono_aux pi_pos h2.le).2 hX'
  · have hX' : (X : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hX).le
    push_cast; exact (div_mono_aux h0 h1.le).1 hX'

theorem le_hiPi (X : ℚ) : X / π ≤ (hiPi X : ℝ) := by
  have h1 := piLo_lt; have h2 := lt_piHi; have h0 := piLo_pos
  unfold hiPi
  split_ifs with hX
  · have hX' : (0 : ℝ) ≤ X := by exact_mod_cast hX
    push_cast; exact (div_mono_aux h0 h1.le).2 hX'
  · have hX' : (X : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hX).le
    push_cast; exact (div_mono_aux pi_pos h2.le).1 hX'

theorem loPi2_le (X : ℚ) : (loPi2 X : ℝ) ≤ X / π ^ 2 := by
  have h1 := piLo_lt; have h2 := lt_piHi; have h0 := piLo_pos
  have s1 : (piLo : ℝ) ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ h0.le h1.le 2
  have s2 : π ^ 2 ≤ (piHi : ℝ) ^ 2 := pow_le_pow_left₀ pi_pos.le h2.le 2
  unfold loPi2
  split_ifs with hX
  · have hX' : (0 : ℝ) ≤ X := by exact_mod_cast hX
    push_cast; exact (div_mono_aux (by positivity) s2).2 hX'
  · have hX' : (X : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hX).le
    push_cast; exact (div_mono_aux (by positivity) s1).1 hX'

theorem le_hiPi2 (X : ℚ) : X / π ^ 2 ≤ (hiPi2 X : ℝ) := by
  have h1 := piLo_lt; have h2 := lt_piHi; have h0 := piLo_pos
  have s1 : (piLo : ℝ) ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ h0.le h1.le 2
  have s2 : π ^ 2 ≤ (piHi : ℝ) ^ 2 := pow_le_pow_left₀ pi_pos.le h2.le 2
  unfold hiPi2
  split_ifs with hX
  · have hX' : (0 : ℝ) ≤ X := by exact_mod_cast hX
    push_cast; exact (div_mono_aux (by positivity) s1).2 hX'
  · have hX' : (X : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hX).le
    push_cast; exact (div_mono_aux (by positivity) s2).1 hX'

/-- `Xₙ = (A−8)cₙ/8 − 6A(n+1)bₙ`, where `Jₙ = aₙ + bₙπ`, so that `qₙ = Xₙ/π + Yₙ/π²`. -/
def qX (n : ℕ) : ℚ := (1179 / 100 - 8) * cQ n / 8 - 6 * (1179 / 100) * (n + 1) * (Jq n).2
/-- `Yₙ = −6A(n+1)aₙ`, where `Jₙ = aₙ + bₙπ`, so that `qₙ = Xₙ/π + Yₙ/π²`. -/
def qY (n : ℕ) : ℚ := -6 * (1179 / 100) * (n + 1) * (Jq n).1

theorem qR_eq (n : ℕ) : qR n = (qX n : ℝ) / π + (qY n : ℝ) / π ^ 2 := by
  unfold qR qX qY
  rw [Jint_eq, ← cQ_eq]
  have hA : Acst = 1179 / 100 := rfl
  rw [hA]
  have := pi_pos.ne'
  push_cast
  field_simp
  ring

/-- A rational lower bound of `qₙ`, used in place of `q_j⁻` of Lemma A.1. -/
def qLo (n : ℕ) : ℚ := loPi (qX n) + loPi2 (qY n)
/-- A rational upper bound of `qₙ`, used in place of `q_j⁺` of Lemma A.1. -/
def qHi (n : ℕ) : ℚ := hiPi (qX n) + hiPi2 (qY n)

theorem qLo_le (n : ℕ) : (qLo n : ℝ) ≤ qR n := by
  rw [qR_eq, qLo]; push_cast; linarith [loPi_le (qX n), loPi2_le (qY n)]

theorem le_qHi (n : ℕ) : qR n ≤ (qHi n : ℝ) := by
  rw [qR_eq, qHi]; push_cast; linarith [le_hiPi (qX n), le_hiPi2 (qY n)]

end D4Packing.Scalar
