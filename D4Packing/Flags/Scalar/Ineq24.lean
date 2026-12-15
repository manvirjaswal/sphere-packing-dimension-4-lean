/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.PsiLowerBound
import D4Packing.Flags.Scalar.LemmaA2
import D4Packing.Flags.Scalar.SignTest24
import D4Packing.Flags.Scalar.Coeffs24R1lo
import D4Packing.Flags.Scalar.Coeffs24R1hi
import D4Packing.Flags.Scalar.Coeffs24R2lo
import D4Packing.Flags.Scalar.Coeffs24R2hi
import D4Packing.Flags.Scalar.Coeffs24G2

/-!
# The inequality (2.4)

(2.4) for the `F` of (2.1): `(F(a, b, c, d) − F(0, b, c, d))/a ≥ 0` for `a > 0`. It follows from the
pointwise inequality `Ψ₀(z) ≤ Ψ_a(z)` (`ineq24_of_pointwise`), which is the lower bound
`psi_diff_ge` of `Ψ_a − Ψ₀` made nonnegative by the sign tests of the polynomial `G` of
`SignTest24`: with `P = P_w(a)` (Lemma A.2) for `a ≤ 13/20`, and with `P = 0` for `a ≥ 13/20`. This
differs from the proof in Appendix A.3, which applies the integral test of Appendix A.5 to
`∫₀¹ R_* dω`.
-/

namespace D4Packing.Scalar

open Real D4Packing.CellBounds Finset D4Packing.PackingBounds

theorem ev2q_region (b0 l : ℚ) (G : P2) (x t :
    ℝ) : ev2q (regionY b0 l G) x t = ev2q G x (b0 + l * t) := by
  unfold ev2q regionY
  rw [pv_map]
  congr 1
  funext r
  simp only [Function.comp, evq_comp, evq_lin]

theorem ev2q_q4Gk (P : List ℚ) (k1 k2 : ℚ) (x y : ℝ) :
    ev2q (q4Gk P k1 k2) x y = ev2q q4G0 x y + k1 * ev2q (q4G1 P) x y + k2 * ev2q q4G2 x y := by
  unfold q4Gk; rw [ev2q_add, ev2q_add, ev2q_smul, ev2q_smul]; ring

/-- A polynomial in two variables whose cleared integer form `Z` passes the sign test in two
variables is nonnegative on `[0, 1]²`. -/
theorem q4_sound {P : P2} {Z : List (List ℤ)} (hd : q4data P Z = true) (hz : chk2 0 true Z = true)
    {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : 0 ≤ ev2q P x y := by
  unfold q4data at hd
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
  obtain ⟨⟨hD, hok⟩, heq⟩ := hd
  have := chk2_sound 0 true _ hz x y hx0 hx1 hy0 hy1
  rw [← heq, ev2_toZ2 _ _ hok] at this
  have hD' : (0 : ℝ) < (denL P : ℝ) := by exact_mod_cast hD
  exact (mul_nonneg_iff_of_pos_left hD').mp this

/-- `q4_sound` with a given denominator `D > 0` in place of `denL P`. -/
theorem q4_sound_of_okD {D : ℕ} {P : P2} {Z : List (List ℤ)} (hD : 0 < D) (hd : okD D P Z = true)
    (hz : chk2 0 true Z = true) {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ ev2q P x y := by
  unfold okD at hd
  simp only [Bool.and_eq_true, beq_iff_eq] at hd
  have := chk2_sound 0 true _ hz x y hx0 hx1 hy0 hy1
  rw [← hd.2, ev2_toZ2 _ _ hd.1] at this
  have hD' : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  exact (mul_nonneg_iff_of_pos_left hD').mp this

/-- From the two rational values of `κ₁` and the lower value of `κ₂` to `κ₁ = 1/π`, `κ₂ = 1/π²`. -/
theorem kappa_combine {g0 g1 g2 : ℝ}
    (hlo : 0 ≤ g0 + ((1 / piHi : ℚ) : ℝ) * g1 + ((1 / piHi ^ 2 : ℚ) : ℝ) * g2)
    (hhi : 0 ≤ g0 + ((1 / piLo : ℚ) : ℝ) * g1 + ((1 / piHi ^ 2 : ℚ) : ℝ) * g2) (h2 : 0 ≤ g2) :
    0 ≤ g0 + 1 / π * g1 + 1 / π ^ 2 * g2 := by
  have h1 := piLo_lt
  have h3 := lt_piHi
  have hp := piLo_pos
  push_cast at hlo hhi
  have k1lo : 1 / (piHi : ℝ) ≤ 1 / π := one_div_le_one_div_of_le pi_pos h3.le
  have k1hi : 1 / π ≤ 1 / (piLo : ℝ) := one_div_le_one_div_of_le hp h1.le
  have k2lo : 1 / (piHi : ℝ) ^ 2 ≤ 1 / π ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ pi_pos.le h3.le 2)
  have hk2 : 0 ≤ (1 / π ^ 2 - 1 / (piHi : ℝ) ^ 2) * g2 := mul_nonneg (by linarith) h2
  rcases le_total 0 g1 with hg | hg
  · have : 1 / (piHi : ℝ) * g1 ≤ 1 / π * g1 := mul_le_mul_of_nonneg_right k1lo hg
    nlinarith
  · have : 1 / (piLo : ℝ) * g1 ≤ 1 / π * g1 := mul_le_mul_of_nonpos_right k1hi hg
    nlinarith

/-- `B²P ≤ W(a)/B^(3/2)` with `P = P_w(a)`, from Lemma A.2. -/
theorem hW_Pw {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    (1 - a) ^ 2 * bern coW a ≤ WA a / (1 - a) ^ (3 / 2 : ℝ) := by
  have h := lemPw ha0 ha1.le
  have hB : 0 < 1 - a := by linarith
  have hs : 0 < √(1 + a) := Real.sqrt_pos.mpr (by linarith)
  have hr : 0 < (1 - a) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hB _
  have e : (1 - a) ^ (7 / 2 : ℝ) = (1 - a) ^ 2 * (1 - a) ^ (3 / 2 : ℝ) := by
    rw [show (7 / 2 : ℝ) = 2 + 3 / 2 by norm_num, Real.rpow_add hB, Real.rpow_two]
  rw [e] at h
  unfold WA
  rw [div_div, le_div_iff₀ (mul_pos hs hr)]
  linarith [h]

/-- (2.4) in pointwise form, from the sign tests of `G` on `B ∈ [7/20, 1]` with `P = P_w(a)` and on
`B ∈ [0, 7/20]` with `P = 0`. -/
theorem psi_mono {a z : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hz0 : 0 ≤ z) (hz1 : z ≤ Lm 3 a) :
    PsiA 0 z ≤ PsiA a z := by
  have hB : 0 < 1 - a := by linarith
  have hLm : Lm 3 a = 2 * (1 - a) / (2 + (1 - a)) := by rw [Lm3_val]; congr 1; ring
  have hzy : (1 - a) * (z / (1 - a)) = z := by field_simp
  have hξ : (2 + (1 - a)) * (z / (1 - a)) / 2 = (2 + (1 - a)) * z / (2 * (1 - a)) := by field_simp
  have hξ0 : 0 ≤ (2 + (1 - a)) * (z / (1 - a)) / 2 := by positivity
  have hξ1 : (2 + (1 - a)) * (z / (1 - a)) / 2 ≤ 1 := by
    rw [hξ, div_le_one (by positivity)]
    rw [hLm, le_div_iff₀ (by positivity)] at hz1
    linarith
  have hg2 : 0 ≤ ev2q q4G2 ((2 + (1 - a)) * (z / (1 - a)) / 2) (1 - a) :=
    q4_sound q4d_G2 q4z_G2 hξ0 hξ1 hB.le (by linarith)
  have h1B : 1 - (1 - a) = a := by ring
  have hpos : 0 < (2 + (1 - a)) ^ 42 := by positivity
  -- the polynomial at `κ₁ = 1/π`, `κ₂ = 1/π²` is `(2+B)^42` times the lower bound of `Ψ_a − Ψ₀`
  have hid : ∀ P' : List ℚ, ev2q q4G0 ((2 + (1 - a)) * (z / (1 - a)) / 2) (1 - a)
      + 1 / π * ev2q (q4G1 P') ((2 + (1 - a)) * (z / (1 - a)) / 2) (1 - a)
      + 1 / π ^ 2 * ev2q q4G2 ((2 + (1 - a)) * (z / (1 - a)) / 2) (1 - a)
      = (2 + (1 - a)) ^ 42 * (6 * Acst / π ^ 2 * ∑ j ∈ range 43, z ^ j *
          ∑ i ∈ range (43 - j), (alphaQ i j : ℝ) * (1 - (1 - a) ^ i)
        + (Acst - 8) / (8 * π) * ∑ j ∈ range 43,
          cR j * ((1 - a) ^ 2 * evq P' (1 - a) * (z / (1 - a)) ^ j - z ^ j) - a * eps2Q) := by
    intro P'
    rw [eG0, eG1, eG2, hzy, h1B]; ring
  rcases le_total a (13 / 20) with ha | ha
  · -- `a ≤ 13/20`: `P = P_w(a)`, `B ∈ [7/20, 1]`
    have hP' : evq PwB (1 - a) = bern coW a := by
      unfold PwB; rw [evq_comp, evq_lin, evq_pwLit]; congr 1; push_cast; ring
    have hT : 1 / 4 ≤ a ∨ (1 - a) ^ 3 ≤ (1 - a) ^ 2 * bern coW a := by
      rcases le_total (1 / 4) a with h | h
      · exact Or.inl h
      · right
        have := Pw_low ha0.le h
        have : (1 - a) ^ 2 * (1 - a) ≤ (1 - a) ^ 2 * bern coW a :=
          mul_le_mul_of_nonneg_left this (sq_nonneg _)
        nlinarith
    have hD := psi_diff_ge ha0 ha1 hz0 hz1 (hW_Pw ha0.le ha1) hT
    have ht0 : 0 ≤ ((1 - a) - 7 / 20) / (13 / 20) := by apply div_nonneg <;> linarith
    have ht1 : ((1 - a) - 7 / 20) / (13 / 20) ≤ 1 := by rw [div_le_one (by norm_num)]; linarith
    have hB' : (((7 / 20 : ℚ) : ℝ) + ((13 / 20 : ℚ) : ℝ) *
        (((1 - a) - 7 / 20) / (13 / 20))) = 1 - a := by
      push_cast; field_simp; ring
    have hlo := q4_sound_of_okD (by decide) q4d_R2lo q4z_R2lo hξ0 hξ1 ht0 ht1
    have hhi := q4_sound_of_okD (by decide) q4d_R2hi q4z_R2hi hξ0 hξ1 ht0 ht1
    rw [q4R2lo, ev2q_region, hB', ev2q_q4Gk] at hlo
    rw [q4R2hi, ev2q_region, hB', ev2q_q4Gk] at hhi
    have hG := kappa_combine hlo hhi hg2
    rw [hid PwB, hP'] at hG
    have := (mul_nonneg_iff_of_pos_left hpos).mp hG
    linarith
  · -- `a ≥ 13/20`: `P = 0`, `B ∈ [0, 7/20]`
    have hP' : evq [] (1 - a) = (0 : ℝ) := evq_nil _
    have hW0 : (1 - a) ^ 2 * 0 ≤ WA a / (1 - a) ^ (3 / 2 : ℝ) := by
      rw [mul_zero]; exact div_nonneg (WA_nonneg a) (Real.rpow_nonneg hB.le _)
    have hD := psi_diff_ge ha0 ha1 hz0 hz1 hW0 (Or.inl (by linarith))
    have ht0 : 0 ≤ (1 - a) / (7 / 20) := by apply div_nonneg <;> linarith
    have ht1 : (1 - a) / (7 / 20) ≤ 1 := by rw [div_le_one (by norm_num)]; linarith
    have hB' : (((0 : ℚ) : ℝ) + ((7 / 20 : ℚ) : ℝ) * ((1 - a) / (7 / 20))) = 1 - a := by
      push_cast; field_simp; ring
    have hlo := q4_sound_of_okD (by decide) q4d_R1lo q4z_R1lo hξ0 hξ1 ht0 ht1
    have hhi := q4_sound_of_okD (by decide) q4d_R1hi q4z_R1hi hξ0 hξ1 ht0 ht1
    rw [q4R1lo, ev2q_region, hB', ev2q_q4Gk] at hlo
    rw [q4R1hi, ev2q_region, hB', ev2q_q4Gk] at hhi
    have hG := kappa_combine hlo hhi hg2
    rw [hid [], hP'] at hG
    have := (mul_nonneg_iff_of_pos_left hpos).mp hG
    linarith

/-- **(2.4)** For `0 ≤ a ≤ b ≤ c ≤ d ≤ 1` with `a < 1`,
`R = (F(a, b, c, d) − F(0, b, c, d))/a ≥ 0` (for `a > 0`; the limit at `a = 0` is not stated). -/
theorem ineq24 : ∀ a b c d, Region a b c d → 0 < a → 0 ≤ (Fabcd a b c d - Fabcd 0 b c d) / a :=
  ineq24_of_pointwise (fun _ _ ha ha1 hz0 hz1 => psi_mono ha ha1 hz0 hz1)

end D4Packing.Scalar
