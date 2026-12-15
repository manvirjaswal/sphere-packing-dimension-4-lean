/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.FAtZero

/-!
# The term with `t⁻³` of `F(0,0,0,1)`

At `(a, b, c, d) = (0, 0, 0, 1)`, `t² = 1/3 + u²/6 + v²/2`, and `I₂ = 𝔼 t⁻³ = π`, by explicit
antiderivatives in `v` and then in `u`. With the bound of the other integral of (2.1), this gives
`F(0,0,0,1) ≥ 0`.
-/

namespace D4Packing.Scalar

open D4Packing.CellBounds Real intervalIntegral D4Packing.PackingBounds

/-- The antiderivative in `v`: `d/dv [(v/α) (α + v²/2)^(−1/2)] = (α + v²/2)^(−3/2)`. -/
theorem hasDerivAt_inner {α : ℝ} (hα : 0 < α) (v : ℝ) :
    HasDerivAt (fun v =>
        v / α * (α + v ^ 2 / 2) ^ (-1 / 2 : ℝ)) ((α + v ^ 2 / 2) ^ (-3 / 2 : ℝ)) v := by
  have hq : 0 < α + v ^ 2 / 2 := by positivity
  have h1 : HasDerivAt (fun v => α + v ^ 2 / 2) v v := by
    have := ((hasDerivAt_pow 2 v).div_const 2).const_add α
    convert this using 1; push_cast; ring
  have h2 := h1.rpow_const (p := (-1 / 2 : ℝ)) (Or.inl hq.ne')
  have h3 := ((hasDerivAt_id v).div_const α).mul h2
  refine h3.congr_deriv ?_
  have e1 : (α + v ^ 2 / 2) ^ (-1 / 2 : ℝ) = (α + v ^ 2 / 2) * (α + v ^ 2 / 2) ^ (-3 / 2 : ℝ) := by
    rw [show (-1 / 2 : ℝ) = 1 + (-3 / 2) by norm_num, Real.rpow_add hq, Real.rpow_one]
  have e2 : (-1 / 2 : ℝ) - 1 = -3 / 2 := by norm_num
  rw [e2, e1]
  simp only [id]
  field_simp
  ring

theorem inner_integral {α : ℝ} (hα : 0 < α) (u : ℝ) :
    ∫ v in (0 : ℝ)..u, (α + v ^ 2 / 2) ^ (-3 / 2 : ℝ) = u / α * (α + u ^ 2 / 2) ^ (-1 / 2 : ℝ) := by
  rw [integral_eq_sub_of_hasDerivAt (fun v _ => hasDerivAt_inner hα v)]
  · simp
  · apply Continuous.intervalIntegrable
    exact Continuous.rpow_const (by fun_prop) (fun v => Or.inl (by positivity))

theorem rpow_neg_half {x : ℝ} (hx : 0 < x) : x ^ (-1 / 2 : ℝ) = 1 / √x := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2)
      by norm_num, Real.rpow_neg hx.le, Real.sqrt_eq_rpow, inv_eq_one_div]

/-- The antiderivative in `u`, `12 arctan(√(1+2u²)/√3)`, of the integral in `v` times `2`. -/
theorem hasDerivAt_outer (u : ℝ) :
    HasDerivAt (fun u => 12 * arctan (√(1 + 2 * u ^ 2) / √3))
      (2 * (u / (1 / 3 + u ^ 2 / 6) * (1 / 3 + u ^ 2 / 6 + u ^ 2 / 2) ^ (-1 / 2 : ℝ))) u := by
  have hq : 0 < 1 + 2 * u ^ 2 := by positivity
  have h3 : 0 < √3 := by positivity
  have hw : 0 < √(1 + 2 * u ^ 2) := Real.sqrt_pos.mpr hq
  have h1 : HasDerivAt (fun u => 1 + 2 * u ^ 2) (4 * u) u := by
    have := ((hasDerivAt_pow 2 u).const_mul 2).const_add 1
    convert this using 1; push_cast; ring
  have h2 := (h1.sqrt hq.ne').div_const √3
  have h4 := (h2.arctan).const_mul 12
  refine h4.congr_deriv ?_
  have e : (1 / 3 + u ^ 2 / 6 + u ^ 2 / 2) ^ (-1 / 2 : ℝ) = √3 / √(1 + 2 * u ^ 2) := by
    rw [rpow_neg_half
        (by positivity), show 1 / 3 + u ^ 2 / 6 + u ^ 2 / 2 = (1 + 2 * u ^ 2) / 3 by ring,
      Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 3)]
    field_simp
  rw [e]
  have hsq : √(1 + 2 * u ^ 2) ^ 2 = 1 + 2 * u ^ 2 := Real.sq_sqrt hq.le
  have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [div_pow, hsq, h33]
  generalize √(1 + 2 * u ^ 2) = w at hw ⊢
  generalize √3 = r at h3 h33 ⊢
  field_simp
  rw [h33]
  ring

theorem arctan_inv_sqrt3 : arctan (1 / √3) = π / 6 := by
  rw [← Real.tan_pi_div_six]
  exact Real.arctan_tan (by linarith [pi_pos]) (by linarith [pi_pos])

/-- `I₂ = 𝔼 t⁻³ = π` for `t² = 1/3 + u²/6 + v²/2`. -/
theorem I2_eq : Etri (fun u v => (1 / 3 + u ^ 2 / 6 + v ^ 2 / 2) ^ (-3 / 2 : ℝ)) = π := by
  unfold Etri
  have hin : ∀ u : ℝ, ∫ v in (0 : ℝ)..u, (1 / 3 + u ^ 2 / 6 + v ^ 2 / 2) ^ (-3 / 2 : ℝ) =
      u / (1 / 3 + u ^ 2 / 6) * (1 / 3 + u ^ 2 / 6 + u ^ 2 / 2) ^ (-1 / 2 : ℝ) :=
    fun u => inner_integral (by positivity) u
  simp_rw [hin]
  rw [← intervalIntegral.integral_const_mul]
  rw [integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_outer u)]
  · have e1 : √(1 + 2 * (1 : ℝ) ^ 2) / √3 = 1 := by norm_num
    have e0 : √(1 + 2 * (0 : ℝ) ^ 2) / √3 = 1 / √3 := by norm_num
    simp only [e1, e0, arctan_one, arctan_inv_sqrt3]
    ring
  · apply Continuous.intervalIntegrable
    apply continuous_const.mul
    apply Continuous.mul
    · apply Continuous.div continuous_id (by fun_prop)
      intro u; positivity
    · exact Continuous.rpow_const (by fun_prop) (fun u => Or.inl (by positivity))

/-- `𝔼 θ(z) = 𝔼 t⁻³ = π` at `(a, b, c, d) = (0, 0, 0, 1)`. -/
theorem Etri_tht_F1 : Etri (fun u v => tht (clamp (zf (2 / 3) (1 / 2) 0 u v))) = π := by
  rw [← I2_eq]
  apply Etri_congr
  intro u v h
  have hT : Tord (2 / 3) (1 / 2) 0 := ⟨le_rfl, by norm_num, by norm_num, le_rfl⟩
  have r := zf_range hT h
  rw [clamp_of r.1 r.2]
  unfold tht zf
  have hp : 0 < 1 / 3 + u ^ 2 / 6 + v ^ 2 / 2 := by positivity
  rw [show 1 - (2 / 3 * (1 - u ^ 2) + 1 / 2 * (u ^ 2 - v ^ 2) + 0 * v ^ 2) = 1 / 3 + u ^ 2 / 6 + v ^
      2 / 2 by ring,
    show (-3 / 2 : ℝ) = -(3 / 2) by norm_num, Real.rpow_neg hp.le, one_div]

end D4Packing.Scalar
