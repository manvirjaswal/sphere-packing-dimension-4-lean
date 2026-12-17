/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq26PolyValue

/-!
# (2.6) from the sign test

(2.6) for the `F` of (2.1), for `c > 0`, from the vanishing of the rows of `GtFull` beyond `T₅⁴¹`
and the sign test of `Q6`: the substitution `T₄ = ξ/2`, `T₅ = 2ξη/(4+ξ)` covers the domain, and `Q6`
is a positive multiple of a lower bound of the left side of (2.6) minus its right side.
-/

namespace D4Packing.Scalar

open D4Packing.CellBounds Real Finset D4Packing.PackingBounds

/-- The value of `Q6` with `Gt` replaced by an arbitrary function. -/
noncomputable def Q6val (Gf : ℝ → ℝ → ℝ) (ξ η : ℝ) : ℝ :=
  -1 / 2 * (1 - ξ / 2) * (4 - ξ) ^ 7 * (16 + ξ * (4 - 20 * η + ξ * (4 * η))) *
      ((4 + ξ) ^ 41 * Gf (2 * ξ * η / (4 + ξ)) (ξ / 2 - 1 / 2))
    - epsQ * (4 - ξ) ^ 7 * (16 + ξ * (4 - 20 * η + ξ * (4 * η))) * (4 + ξ) ^ 41
    + ξ / 2 * ((4 - ξ) ^ 7 * bern pC (3 * ξ / (4 - ξ))) * (16 + ξ *
        (4 - 20 * η + ξ * (4 * η))) * (4 + ξ) ^ 41
    - (4 + ξ) ^ 6 * bern rH (5 * ξ * η / (4 + ξ)) * (2 - ξ) * (8 + ξ * (2 - 6 * η)) * (4 -
        ξ) ^ 7 * (4 + ξ) ^ 35

set_option maxHeartbeats 1000000 in
/-- (2.6) for `c > 0`, given a lower bound of the difference quotient through some `Gf` and
`Q6val Gf ≥ 0` on `[0, 1]²`. -/
theorem ineq26_core (Gf : ℝ → ℝ → ℝ)
    (hlow0 : ∀ c d : ℝ, 0 < c → c ≤ d → d ≤ 1 →
      -(1 - Lm 4 c) / 2 * Gf (Lm 5 d) (Lm 4 c - 1 / 2) - gT 43 / 8 ≤
          (Fabcd 0 0 c d - Fabcd 0 0 0 d) / c)
    (hQ : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ Q6val Gf x y) :
    ∀ a b c d, Region a b c d → 0 < c →
      Hfun d / (1 + d - c) ≤ (Fabcd 0 0 c d - Fabcd 0 0 0 d) / c + Cfun c * pm 4 c := by
  intro a b c d hR hc0
  obtain ⟨ha, hab, hbc, hcd, hd1, _⟩ := hR
  have hd0 : 0 ≤ d := hc0.le.trans hcd
  have hc1 : c ≤ 1 := hcd.trans hd1
  have hlow := hlow0 c d hc0 hcd hd1
  clear hlow0
  set T4 := Lm 4 c with hT4
  set T5 := Lm 5 d with hT5
  have hT4e : T4 * (2 - c) = 1 - c := by
    rw [hT4]; unfold Lm; push_cast
    rw [div_mul_eq_mul_div, div_eq_iff (by linarith)]; ring
  have hT4n : 0 ≤ T4 := Lm_nonneg (by norm_num) hc0.le hc1
  have hT4h : T4 ≤ 1 / 2 := by nlinarith
  have hT5e : T5 * (5 - 3 * d) = 2 * (1 - d) := by
    rw [hT5]; unfold Lm; push_cast
    rw [div_mul_eq_mul_div, div_eq_iff (by linarith)]; ring
  have hT5n : 0 ≤ T5 := Lm_nonneg (by norm_num) hd0 hd1
  -- `T₅ ≤ L₅(c) = 2T₄/(2+T₄)`, as `d ≥ c`
  have hT5c : T5 * (4 + 2 * T4) ≤ 4 * T4 := by
    have hL : Lm 5 d ≤ Lm 5 c := by
      unfold Lm; push_cast
      rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]; nlinarith
    have hLc : Lm 5 c * (4 + 2 * T4) = 4 * T4 := by
      have h5c : Lm 5 c * (5 - 3 * c) = 2 * (1 - c) := by
        unfold Lm; push_cast
        rw [div_mul_eq_mul_div, div_eq_iff (by linarith)]; ring
      have h2c : (0 : ℝ) < 2 - c := by linarith
      have h53 : (0 : ℝ) < 5 - 3 * c := by linarith
      -- `(4 + 2T₄)(2 − c) = 10 − 6c = 2(5 − 3c)`
      have k1 : (4 + 2 * T4) * (2 - c) = 2 * (5 - 3 * c) := by linear_combination 2 * hT4e
      have k2 : Lm 5 c * (4 + 2 * T4) * (2 - c) = 4 * T4 * (2 - c) := by
        rw [mul_assoc, k1]; linear_combination 2 * h5c - 4 * hT4e
      exact mul_right_cancel₀ h2c.ne' k2
    have := mul_le_mul_of_nonneg_right hL (by linarith : (0 : ℝ) ≤ 4 + 2 * T4)
    linarith
  set ξ := 2 * T4 with hξ
  set W := 4 + ξ with hW
  have hξ0 : 0 ≤ ξ := by linarith
  have hξ1 : ξ ≤ 1 := by linarith
  have hW0 : 0 < W := by linarith
  have hT5W : T5 * W ≤ 2 * ξ := by rw [hW, hξ]; linarith
  set η := if ξ = 0 then 0 else T5 * W / (2 * ξ) with hη
  have hη2 : T5 * W = 2 * ξ * η := by
    by_cases h : ξ = 0
    · have : T5 * W = 0 := le_antisymm (by rw [h] at hT5W; linarith) (mul_nonneg hT5n hW0.le)
      rw [this, hη, ite_eq_left h, h]; ring
    · rw [hη, ite_eq_right h]; field_simp
  have hη0 : 0 ≤ η := by
    rw [hη]; split_ifs with h
    · exact le_rfl
    · exact div_nonneg (mul_nonneg hT5n hW0.le) (by positivity)
  have hη1 : η ≤ 1 := by
    rw [hη]; split_ifs with h
    · norm_num
    · rw [div_le_one (by positivity)]; exact hT5W
  have hT5x : T5 = 2 * ξ * η / W := by rw [← hη2]; field_simp
  -- the sign test at `(ξ, η)`, with `T₄ = ξ/2`, `T₅ = 2ξη/(4+ξ)`
  have hQv := hQ ξ η hξ0 hξ1 hη0 hη1
  unfold Q6val at hQv
  rw [← hW] at hQv
  rw [← hT5x, show ξ / 2 - 1 / 2 = T4 - 1 / 2 by rw [hξ]; ring] at hQv
  -- `C(c) = 𝓑_p(3ξ/(4−ξ))`, `H(d) = 𝓑_r(5ξη/W)`, `p₄(c) = T₄`
  have hL3 : 3 / 2 * Lm 3 c = 3 * (1 - c) / (3 - c) := by
    unfold Lm; push_cast; field_simp; ring
  have hC : Cfun c = bern pC (3 * ξ / (4 - ξ)) := by
    have e : Cfun c = bern pC (3 / 2 * Lm 3 c) := rfl
    rw [e]; congr 1
    rw [hL3, div_eq_div_iff (by linarith) (by linarith)]
    linear_combination (-6 * (2 - c)) * hξ - 12 * hT4e
  have hHd : Hfun d = bern rH (5 * ξ * η / W) := by
    have e : Hfun d = bern rH (5 / 2 * T5) := rfl
    rw [e, hT5x]; congr 1; ring
  have hp4 : pm 4 c = T4 := by
    have e : pm 4 c = (((4 : ℕ) : ℝ) - 2) * T4 / 2 := rfl
    rw [e]; push_cast; ring
  rw [hC, hHd, hp4]
  -- `(1 + d − c)(2 − ξ)(8 + 2ξ − 6ξη) = N W`, from `(2−ξ)(2−3T₅)(1+d−c) = 4 + (2ξ−10)T₅`
  have hcx : c * (2 - ξ) = 2 * (1 - ξ) := by linear_combination (2 - c) * hξ + 2 * hT4e
  have hdx : d * (2 - 3 * T5) = 2 - 5 * T5 := by linear_combination hT5e
  have hfac : (1 + d - c) * ((2 - ξ) * (8 + ξ * (2 - 6 * η))) = 16 + ξ * (4 - 20 * η + ξ *
      (4 * η)) := by
    have k : 8 + ξ * (2 - 6 * η) = W * (2 - 3 * T5) := by rw [hW]; linear_combination 3 * hη2
    rw [k]
    have : (1 + d - c) * (2 - ξ) * (2 - 3 * T5) = 4 + (2 * ξ - 10) * T5 := by
      linear_combination (2 - ξ) * hdx - (2 - 3 * T5) * hcx
    have h2 : 16 + ξ * (4 - 20 * η + ξ * (4 * η)) = W * (4 + (2 * ξ - 10) * T5) := by
      rw [hW]; linear_combination (-(2 * ξ - 10)) * hη2
    rw [h2, ← this]; ring
  have hdc : 0 < 1 + d - c := by linarith
  have hB2 : 0 < (2 - ξ) * (8 + ξ * (2 - 6 * η)) := by
    have := mul_le_of_le_one_right hξ0 hη1
    apply mul_pos (by linarith); linarith
  set NW := 16 + ξ * (4 - 20 * η + ξ * (4 * η)) with hNW
  have hNW0 : 0 < NW := by rw [← hfac]; exact mul_pos hdc hB2
  set K := (4 - ξ) ^ 7 with hK
  have hK0 : 0 < K := by rw [hK]; apply pow_pos; linarith
  set Fac := K * NW * W ^ 41 with hFac
  have hFac0 : 0 < Fac := by positivity
  set Hr := bern rH (5 * ξ * η / W) with hHr
  set Bp := bern pC (3 * ξ / (4 - ξ)) with hBp
  set G := Gf T5 (T4 - 1 / 2) with hGd
  set E := -(1 - T4) / 2 * Gf T5 (T4 - 1 / 2) - gT 43 / 8 + T4 * bern pC (3 * ξ / (4 - ξ)) -
    bern rH (5 * ξ * η / W) / (1 + d - c) with hE
  have hval : Fac * E = -1 / 2 * (1 - ξ / 2) * K * NW * (W ^ 41 * Gf T5 (T4 - 1 / 2))
      - (epsQ : ℝ) * K * NW * W ^ 41
      + ξ / 2 * (K * bern pC (3 * ξ / (4 - ξ))) * NW * W ^ 41
      - W ^ 6 * bern rH (5 * ξ * η / W) * (2 - ξ) * (8 + ξ * (2 - 6 * η)) * K * W ^ 35 := by
    rw [hFac, hE, epsQ_cast]
    have hW41 : W ^ 41 = W ^ 6 * W ^ 35 := by rw [← pow_add]
    have hdiv : NW / (1 + d - c) = (2 - ξ) * (8 + ξ * (2 - 6 * η)) := by
      rw [div_eq_iff hdc.ne', ← hfac]; ring
    have : Hr / (1 + d - c) * NW = Hr * ((2 - ξ) * (8 + ξ * (2 - 6 * η))) := by
      rw [← hdiv]; ring
    linear_combination (-(K * W ^ 41)) * this + (-(Hr * ((2 - ξ) * (8 + ξ * (2 - 6 * η))) *
        K)) * hW41 +
      (-(K * NW * W ^ 41 * G) / 4 - K * NW * W ^ 41 * Bp / 2) * hξ
  have hE0 : 0 ≤ E := by
    have : 0 ≤ Fac * E := by rw [hval]; convert hQv using 1
    exact (mul_nonneg_iff_of_pos_left hFac0).mp this
  rw [hE] at hE0
  linarith

end D4Packing.Scalar

namespace D4Packing.Scalar
open D4Packing.CellBounds D4Packing.PackingBounds

/-- **(2.6)**: `(F(0,0,c,d) − F(0,0,0,d))/c + C(c) p₄(c) ≥ H(d)/(1+d−c)` for `c > 0`. (Given the
checks `GtRest` and `Q6 ≥ 0`, which the kernel decides.) -/
theorem ineq26_of (hG : GtRest = true) (hQ : ∀ x y : ℝ,
    0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ ev2q Q6 x y) :
    ∀ a b c d, Region a b c d → 0 < c →
      Hfun d / (1 + d - c) ≤ (Fabcd 0 0 c d - Fabcd 0 0 0 d) / c + Cfun c * pm 4 c := by
  apply ineq26_core (fun T s => ev2q Gt T s)
    (fun c d hc0 hcd hd1 =>
        Fc_lower (fun T s => ev2q Gt T s) (fun T s => sum_diff_eq hG T s) hc0 hcd hd1)
  intro x y hx0 hx1 hy0 hy1
  have := hQ x y hx0 hx1 hy0 hy1
  rw [ev2q_Q6 rfl (by linarith) (by linarith)] at this
  exact this

end D4Packing.Scalar
