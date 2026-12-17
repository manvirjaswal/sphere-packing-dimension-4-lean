/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import D4Packing.Cells.Flags.Average

/-!
# The signs of `C`, `H` and `p_ℓ`

The facts of Section 2.4 that the proof of Proposition 2.8 uses: `C` and `H` are positive on
`[0, 1]`, `C` is nonincreasing, since its Bernstein coefficients are nondecreasing and `L₃` is
decreasing, and `p_ℓ ≥ 0`, with `p₃ > 0` below `1`. Together they are `auxFacts`.
-/

namespace D4Packing.CellBounds

open Finset Set

/-- `𝓑_p` written out in the Bernstein basis of degree `7`, the binomial coefficients multiplied
in. -/
theorem bern_pC_eq (t : ℝ) : bern pC t = (1/10000 : ℝ) * (1 * (1-t)^7) + (29771/100000 :
    ℝ) * (t^1 * (1-t)^6) + (168819/125000 : ℝ) * (t^2 * (1-t)^5) + (46781/20000 :
    ℝ) * (t^3 * (1-t)^4) + (112847/40000 : ℝ) * (t^4 * (1-t)^3) + (338541/200000 :
    ℝ) * (t^5 * (1-t)^2) + (112847/200000 : ℝ) * (t^6 * (1-t)^1) + (16121/200000 :
    ℝ) * (t^7 * 1) := by
  simp only [bern, pC, List.length_cons, List.length_nil, Finset.sum_range_succ,
    Finset.sum_range_zero, List.getD_cons_zero, List.getD_cons_succ]
  norm_num [Nat.choose]
  ring

theorem bern_pC_pos {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) : 0 < bern pC t := by
  rw [bern_pC_eq]
  have u0 : 0 ≤ 1 - t := by linarith
  have e0 : 0 ≤ (1 * (1-t)^7) := by positivity
  have e1 : 0 ≤ (t^1 * (1-t)^6) := by positivity
  have e2 : 0 ≤ (t^2 * (1-t)^5) := by positivity
  have e3 : 0 ≤ (t^3 * (1-t)^4) := by positivity
  have e4 : 0 ≤ (t^4 * (1-t)^3) := by positivity
  have e5 : 0 ≤ (t^5 * (1-t)^2) := by positivity
  have e6 : 0 ≤ (t^6 * (1-t)^1) := by positivity
  have e7 : 0 ≤ (t^7 * 1) := by positivity
  have hs : (1 : ℝ) * (1 * (1-t)^7) + (7 : ℝ) * (t^1 * (1-t)^6) + (21 : ℝ) * (t^2 * (1-t)^5) + (35 :
      ℝ) * (t^3 * (1-t)^4) + (35 : ℝ) * (t^4 * (1-t)^3) + (21 : ℝ) * (t^5 * (1-t)^2) + (7 :
      ℝ) * (t^6 * (1-t)^1) + (1 : ℝ) * (t^7 * 1) = 1 := by ring
  linarith

/-- `𝓑_r` written out in the Bernstein basis of degree `6`, the binomial coefficients multiplied
in. -/
theorem bern_rH_eq (t : ℝ) : bern rH t = (11371/500000 : ℝ) * (1 * (1-t)^6) + (21303/500000 :
    ℝ) * (t^1 * (1-t)^5) + (75117/200000 : ℝ) * (t^2 * (1-t)^4) + (459/3125 :
    ℝ) * (t^3 * (1-t)^3) + (24087/100000 : ℝ) * (t^4 * (1-t)^2) + (6747/100000 :
    ℝ) * (t^5 * (1-t)^1) + (6953/1000000 : ℝ) * (t^6 * 1) := by
  simp only [bern, rH, List.length_cons, List.length_nil, Finset.sum_range_succ,
    Finset.sum_range_zero, List.getD_cons_zero, List.getD_cons_succ]
  norm_num [Nat.choose]
  ring

theorem bern_rH_pos {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) : 0 < bern rH t := by
  rw [bern_rH_eq]
  have u0 : 0 ≤ 1 - t := by linarith
  have e0 : 0 ≤ (1 * (1-t)^6) := by positivity
  have e1 : 0 ≤ (t^1 * (1-t)^5) := by positivity
  have e2 : 0 ≤ (t^2 * (1-t)^4) := by positivity
  have e3 : 0 ≤ (t^3 * (1-t)^3) := by positivity
  have e4 : 0 ≤ (t^4 * (1-t)^2) := by positivity
  have e5 : 0 ≤ (t^5 * (1-t)^1) := by positivity
  have e6 : 0 ≤ (t^6 * 1) := by positivity
  have hs : (1 : ℝ) * (1 * (1-t)^6) + (6 : ℝ) * (t^1 * (1-t)^5) + (15 : ℝ) * (t^2 * (1-t)^4) + (20 :
      ℝ) * (t^3 * (1-t)^3) + (15 : ℝ) * (t^4 * (1-t)^2) + (6 : ℝ) * (t^5 * (1-t)^1) + (1 :
      ℝ) * (t^6 * 1) = 1 := by ring
  linarith

/-- `𝓑_p` in the power basis. -/
noncomputable def bC (t : ℝ) : ℝ := (1/10000 : ℝ) * t ^ 0 + (29701/100000 :
    ℝ) * t ^ 1 + (-54201/125000 : ℝ) * t ^ 2 + (1211/25000 : ℝ) * t ^ 3 + (203959/200000 :
    ℝ) * t ^ 4 + (-177849/100000 : ℝ) * t ^ 5 + (25067/20000 : ℝ) * t ^ 6 + (-40749/125000 :
    ℝ) * t ^ 7
/-- The derivative of `bC`. -/
noncomputable def bC' (t : ℝ) : ℝ := (29701/100000 : ℝ) * t ^ 0 + (-54201/62500 :
    ℝ) * t ^ 1 + (3633/25000 : ℝ) * t ^ 2 + (203959/50000 : ℝ) * t ^ 3 + (-177849/20000 :
    ℝ) * t ^ 4 + (75201/10000 : ℝ) * t ^ 5 + (-285243/125000 : ℝ) * t ^ 6
theorem bern_pC_eq_bC (t : ℝ) : bern pC t = bC t := by rw [bern_pC_eq]; unfold bC; ring
theorem hasDerivAt_bC (t : ℝ) : HasDerivAt bC (bC' t) t := by
  unfold bC bC'
  have := ((((((((hasDerivAt_const t ((1/10000 : ℝ))).add
      ((hasDerivAt_pow 1 t).const_mul (29701/100000 : ℝ))).add
      ((hasDerivAt_pow 2 t).const_mul (-54201/125000 : ℝ))).add
      ((hasDerivAt_pow 3 t).const_mul (1211/25000 : ℝ))).add
      ((hasDerivAt_pow 4 t).const_mul (203959/200000 : ℝ))).add
      ((hasDerivAt_pow 5 t).const_mul (-177849/100000 : ℝ))).add
      ((hasDerivAt_pow 6 t).const_mul (25067/20000 : ℝ))).add
      ((hasDerivAt_pow 7 t).const_mul (-40749/125000 : ℝ)))
  convert this using 1
  · ext y; simp
  · simp; ring
/-- `bC' ≥ 0` on `[0, 1]`: its Bernstein coefficients in degree `6` are nonnegative. -/
theorem bC'_nonneg {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) : 0 ≤ bC' t := by
  have u0 : 0 ≤ 1 - t := by linarith
  have key : bC' t = (29701/100000 : ℝ) * (1 * (1-t)^6) + (228711/250000 :
      ℝ) * (t^1 * (1-t)^5) + (26439/100000 : ℝ) * (t^2 * (1-t)^4) + (3857/2000 :
      ℝ) * (t^3 * (1-t)^3) + (0 : ℝ) * (t^4 * (1-t)^2) + (0 : ℝ) * (t^5 * (1-t)^1) + (0 :
      ℝ) * (t^6 * 1) := by unfold bC'; ring
  rw [key]
  positivity

theorem bC_monotoneOn : MonotoneOn bC (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · exact fun x _ => (hasDerivAt_bC x).continuousAt.continuousWithinAt
  · exact fun x _ => (hasDerivAt_bC x).differentiableAt.differentiableWithinAt
  · intro x hx; rw [interior_Icc] at hx; rw [(hasDerivAt_bC
        x).deriv]; exact bC'_nonneg hx.1.le hx.2.le

theorem Lm_nonneg {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ Lm m x := by
  unfold Lm
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  apply div_nonneg (by linarith)
  nlinarith

theorem Lm_le {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Lm m x ≤ 2 / m := by
  unfold Lm
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hden : 0 < (m : ℝ) - (m - 2) * x := by nlinarith
  rw [div_le_div_iff₀ hden (by linarith)]
  nlinarith

theorem L3_anti {b c : ℝ} (_hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ 1) : Lm 3 c ≤ Lm 3 b := by
  unfold Lm; norm_num
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- The facts `AuxFacts` about `C`, `H` and `p_ℓ` (Section 2.4). -/
theorem auxFacts : AuxFacts where
  C_pos := by
    intro b h0 h1
    unfold Cfun
    have := Lm_nonneg (m := 3) (by norm_num) h0 h1
    have := Lm_le (m := 3) (by norm_num) h0 h1
    exact bern_pC_pos (by positivity) (by norm_num at *; linarith)
  C_anti := by
    intro b c hb hbc hc
    unfold Cfun
    rw [bern_pC_eq_bC, bern_pC_eq_bC]
    have h1 := Lm_nonneg (m := 3) (by norm_num) (hb.trans hbc) hc
    have h2 := Lm_le (m := 3) (by norm_num) hb (hbc.trans hc)
    have h3 := L3_anti hb hbc hc
    have h4 := Lm_nonneg (m := 3) (by norm_num) hb (hbc.trans hc)
    have h5 := Lm_le (m := 3) (by norm_num) (hb.trans hbc) hc
    norm_num at h2 h5
    apply bC_monotoneOn ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩
    linarith
  H_nonneg := by
    intro d h0 h1
    unfold Hfun
    have := Lm_nonneg (m := 5) (by norm_num) h0 h1
    have := Lm_le (m := 5) (by norm_num) h0 h1
    exact (bern_rH_pos (by positivity) (by norm_num at *; linarith)).le
  p3_pos := by
    intro b h0 h1
    unfold pm Lm; norm_num
    apply div_pos (by linarith) (by linarith)
  p_nonneg := by
    intro m hm3 hm5 x h0 h1
    unfold pm
    have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm3
    have := Lm_nonneg (m := m) (by omega) h0 h1
    have : (0:ℝ) ≤ m - 2 := by linarith
    positivity

end D4Packing.CellBounds
