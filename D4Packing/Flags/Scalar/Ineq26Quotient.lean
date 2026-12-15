/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq26Values
import D4Packing.Flags.Scalar.Tail

/-!
# The difference quotient of (2.6)

A lower bound of the difference quotient `(F(0,0,c,d) − F(0,0,0,d))/c` of (2.6), as in Appendix A.4:
the factor `(T₄ − 1/2)/c = −(1−T₄)/2`, the bounds `qHi n ≥ qₙ` for `n ≤ 42`, and the terms with
`n > 42` bounded by `g(43)/8`.
-/

namespace D4Packing.Scalar

open D4Packing.CellBounds Real Finset D4Packing.PackingBounds

theorem zf_ineq26 (T4 T5 u v : ℝ) : zf (2 / 3) T4 T5 u v =
    2 / 3 + ((T4 - 1 / 2) - 1 / 6) * u ^ 2 + (T5 - 1 / 2 - (T4 - 1 / 2)) * v ^ 2 := by
  unfold zf; ring

theorem epsQ_cast : ((epsQ : ℚ) : ℝ) = gT 43 / 8 := by
  unfold epsQ gT; push_cast; ring

/-- The lower bound of the difference quotient of (2.6) in Appendix A.4: for any `V` with
`s V(T₅, s) = Σ_{n≤42} qHi n (𝔼 zⁿ − 𝔼 zⁿ|_{s=0})`, where `s = T₄ − 1/2`,
`(F(0,0,c,d) − F(0,0,0,d))/c ≥ −((1−T₄)/2) V(T₅, T₄ − 1/2) − g(43)/8`. -/
theorem Fc_lower (V : ℝ → ℝ → ℝ)
    (hV : ∀ T s : ℝ, ∑ n ∈ range 43, (qHi n : ℝ) * (EzR n (2 / 3) (s - 1 / 6) (T - 1 / 2 - s) -
      EzR n (2 / 3) (-1 / 6) (T - 1 / 2)) = s * V T
          s) {c d : ℝ} (hc0 : 0 < c) (hcd : c ≤ d) (hd1 : d ≤ 1) :
    -(1 - Lm 4 c) / 2 * V (Lm 5 d) (Lm 4 c - 1 / 2) - gT 43 / 8 ≤
      (Fabcd 0 0 c d - Fabcd 0 0 0 d) / c := by
  have hd0 : 0 ≤ d := hc0.le.trans hcd
  have hc1 : c ≤ 1 := hcd.trans hd1
  set T4 := Lm 4 c with hT4
  set T5 := Lm 5 d with hT5
  have hTo : Tord (2 / 3) T4 T5 := by
    have := Tord_of le_rfl hc0.le hcd hd1; rwa [L3_zero] at this
  have hTo0 : Tord (2 / 3) (1 / 2) T5 := by
    have := Tord_of le_rfl le_rfl hd0 hd1; rwa [L3_zero, L4_zero] at this
  have hT4e : T4 * (2 - c) = 1 - c := by
    rw [hT4]; unfold Lm; push_cast
    rw [div_mul_eq_mul_div, div_eq_iff (by linarith)]; ring
  have hT4h : T4 ≤ 1 / 2 := by nlinarith
  rw [Fabcd_zero le_rfl hc0.le hcd hd1, Fabcd_zero le_rfl le_rfl hd0 hd1, L3_zero, L4_zero, ← hT4,
      ← hT5]
  -- at a fixed point `(u, v)`, by the truncation of the series of `Φ`
  set s := T4 - 1 / 2 with hs
  have hpt : ∀ u v, InTri u v →
      ∑ n ∈ range 43, (qHi n : ℝ) * (zf (2 / 3) T4 T5 u v ^ n - zf (2 / 3) (1 / 2) T5 u v ^
          n) - (-s) * gT 43 / 4 ≤
        PhiZ (2 / 3) T4 T5 u v - PhiZ (2 / 3) (1 / 2) T5 u v := by
    intro u v h
    have r1 := zf_range hTo h
    have r0 := zf_range hTo0 h
    obtain ⟨hv, hvu, hu⟩ := h
    have huv0 : 0 ≤ u ^ 2 - v ^ 2 := by nlinarith
    have huv1 : u ^ 2 - v ^ 2 ≤ 1 := by nlinarith
    have hle : zf (2 / 3) T4 T5 u v ≤ zf (2 / 3) (1 / 2) T5 u v := by
      unfold zf; nlinarith
    have hdiff : zf (2 / 3) (1 / 2) T5 u v - zf (2 / 3) T4 T5 u v ≤ -s := by
      unfold zf; rw [hs]; nlinarith
    unfold PhiZ
    rw [clamp_of r1.1 r1.2, clamp_of r0.1 r0.2]
    have := Phi_diff_ge2 r1.1 hle r0.2 42 (fun n => (qHi n : ℝ)) (fun n _ => le_qHi n)
    have hg := gT_nonneg 43
    nlinarith
  have hcP : ∀ T T', Continuous (Function.uncurry
      (PhiZ (2 / 3) T T')) := fun T T' => PhiZ_cont _ _ _
  have hz : ∀ (n : ℕ) (T T' : ℝ), Continuous (Function.uncurry fun u v =>
      zf (2 / 3) T T' u v ^ n) :=
    fun n T T' => by unfold zf Function.uncurry; fun_prop
  have hcS0 : Continuous (Function.uncurry fun u v =>
      ∑ n ∈ range 43, (qHi n : ℝ) * (zf (2 / 3) T4 T5 u v ^ n - zf (2 / 3) (1 / 2) T5 u v ^ n)) :=
    (continuous_finsetSum _ (fun n _ =>
        continuous_const.mul ((hz n T4 T5).sub (hz n (1 / 2) T5)))).congr
      (fun p => rfl)
  have hcS : Continuous (Function.uncurry fun u v =>
      ∑ n ∈ range 43,
          (qHi n : ℝ) * (zf (2 / 3) T4 T5 u v ^ n - zf (2 / 3) (1 / 2) T5 u v ^ n) - (-s) * gT 43 /
          4) :=
    (hcS0.sub continuous_const).congr (fun p => rfl)
  have hcD : Continuous (Function.uncurry fun u v =>
      PhiZ (2 / 3) T4 T5 u v - PhiZ (2 / 3) (1 / 2) T5 u v) :=
    ((hcP T4 T5).sub (hcP (1 / 2) T5)).congr (fun p => rfl)
  have hmono := Etri_mono hcS hcD hpt
  rw [Etri_sub (hcP T4 T5) (hcP (1 / 2) T5), Etri_sub hcS0 continuous_const, Etri_const,
    Etri_sum _ _ (fun n =>
        (continuous_const.mul ((hz n T4 T5).sub (hz n (1 / 2) T5))).congr (fun p => rfl))]
    at hmono
  have hterm : ∀ n, Etri (fun u v =>
      (qHi n : ℝ) * (zf (2 / 3) T4 T5 u v ^ n - zf (2 / 3) (1 / 2) T5 u v ^ n)) =
      (qHi n : ℝ) * (EzR n (2 / 3) (s - 1 / 6) (T5 - 1 / 2 - s) - EzR n (2 / 3) (-1 / 6)
          (T5 - 1 / 2)) := by
    intro n
    rw [Etri_smul, Etri_sub (hz n T4 T5) (hz n (1 / 2) T5)]
    simp_rw [zf_ineq27]
    simp_rw [zf_ineq26]
    simp only [← hs]
    rw [Etri_zpow, Etri_zpow]
  simp_rw [hterm] at hmono
  rw [hV] at hmono
  -- divide by `c`, with `(T₄ − 1/2)/c = −(1−T₄)/2`
  have hs_c : s = -(1 - T4) / 2 * c := by
    rw [hs]; nlinarith
  have hsc2 : -s ≤ c / 2 := by rw [hs_c]; nlinarith
  rw [le_div_iff₀ hc0]
  have hg := gT_nonneg 43
  have e : (-(1 - T4) / 2 * V T5 s - gT 43 / 8) * c = s * V T5 s - c / 2 * gT 43 / 4 := by
    rw [hs_c]; ring
  rw [e]
  nlinarith

end D4Packing.Scalar
