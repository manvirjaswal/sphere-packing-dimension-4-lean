/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Integral.Gamma
import D4Packing.Flags.Scalar.GaussianCone

/-!
# The measure of the cone as an integral over the chamber

The tools for the Gaussian measure `ν(K)` of the cone `K` as an iterated integral: the linear change
of variables to the frame of the orthoscheme `K`, which maps the chamber onto `K`; the splitting of
an integral over `ℝⁿ⁺¹` into iterated integrals; scaling; and the moment
`∫₀^∞ a³ e^(−s a²) da = 1/(2s²)`.
-/

namespace D4Packing.Scalar

open MeasureTheory Real Finset

/-! ## The orthoscheme frame -/

/-- The matrix with columns `p₁, p₂ − p₁, p₃ − p₂, p₄ − p₃`, where `p₁, …, p₄` span the edges of
`K`; it maps the chamber onto `K`. -/
noncomputable def Lo : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 1/3, 1/6, 1/2; 0, 1/3, 1/6, -1/2; 0, 1/3, -1/3, 0]

theorem Lo_det : Lo.det = -1 / 6 := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Lo]; norm_num

theorem Lo_apply (w : E4) (i : Fin 4) : Matrix.toLin' Lo w i =
    Lo i 0 * w 0 + Lo i 1 * w 1 + Lo i 2 * w 2 + Lo i 3 * w 3 := by
  rw [Matrix.toLin'_apply, mulVec4]

theorem Lo_mem (w : E4) : Matrix.toLin' Lo w ∈ Kc ↔ w ∈ Dch := by
  simp only [Kc, Dch, Set.mem_ofPred_eq, Lo_apply]
  simp [Lo]
  constructor
  · rintro ⟨a, b, c, d⟩; refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨a, b, c, d⟩; refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The quadratic form `|Lo w|² = w₀² + w₁²/3 + w₂²/6 + w₃²/2`. -/
noncomputable def qo (w : E4) : ℝ := w 0 ^ 2 + w 1 ^ 2 / 3 + w 2 ^ 2 / 6 + w 3 ^ 2 / 2

theorem gd_Lo (w : E4) : gd (Matrix.toLin' Lo w) = Real.exp (-qo w) := by
  unfold gd qo; congr 2; rw [norm4]; simp only [Lo_apply]; simp [Lo]; ring

theorem qo_meas : Measurable qo := by unfold qo; fun_prop

/-- `ν(K) = (1/6) ∫_D e^(−q(w)) dw` over the chamber `D`, by the change of variables `x = Lo w`. -/
theorem gν_Kc : gν Kc = ENNReal.ofReal (1 / 6) * ∫⁻ w in Dch, ENNReal.ofReal (Real.exp
    (-qo w)) := by
  have hdet : Lo.det ≠ 0 := by rw [Lo_det]; norm_num
  have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi hdet
  have hLm : Measurable (Matrix.toLin' Lo) := (LinearMap.continuous_of_finiteDimensional
      _).measurable
  set F : E4 → ENNReal := Kc.indicator (fun x => ENNReal.ofReal (gd x)) with hF
  have hFm : Measurable F := (ENNReal.measurable_ofReal.comp gd_meas).indicator Kc_meas
  have h1 : ∫⁻ w, F (Matrix.toLin' Lo w) = ENNReal.ofReal 6 * gν Kc := by
    rw [← lintegral_map hFm hLm, hmap, lintegral_smul_measure, Lo_det]
    unfold gν; rw [← lintegral_indicator Kc_meas]
    congr 1; norm_num
  have h2 : (fun w => F (Matrix.toLin' Lo w)) = Dch.indicator (fun w =>
      ENNReal.ofReal (Real.exp (-qo w))) := by
    funext w
    simp only [hF, Set.indicator]
    by_cases h : w ∈ Dch
    · rw [ite_eq_left ((Lo_mem w).mpr h), ite_eq_left h, gd_Lo]
    · rw [ite_eq_right (fun h' => h ((Lo_mem w).mp h')), ite_eq_right h]
  rw [h2, lintegral_indicator Dch_meas] at h1
  rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-! ## Iterated integrals on `Fin n → ℝ` -/

theorem lint_split {n : ℕ} (f : (Fin (n + 1) → ℝ) → ENNReal) (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ a, ∫⁻ y : Fin n → ℝ, f (Fin.cons a y) := by
  have hp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  refine ((hp.symm.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _) f).symm).trans ?_
  rw [show (volume : Measure (ℝ × (Fin n → ℝ))) = (volume : Measure ℝ).prod volume from rfl]
  rw [lintegral_prod (fun p =>
      f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm p))
    (hf.comp (MeasurableEquiv.measurable _)).aemeasurable]
  congr 1; funext a; congr 1; funext y
  simp [MeasurableEquiv.piFinSuccAbove]
  rfl

theorem lint_one (f : (Fin 1 → ℝ) → ENNReal) : ∫⁻ x, f x = ∫⁻ a, f (fun _ => a) := by
  have hp := volume_preserving_funUnique (Fin 1) ℝ
  exact (hp.symm.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _) f).symm

/-! ## Scaling and the moment -/

theorem lint_scale (f : ℝ → ENNReal) {a : ℝ} (ha : 0 < a) :
    ∫⁻ x, f x = ENNReal.ofReal a * ∫⁻ t, f (a * t) := by
  have h := lintegral_map_equiv (μ := volume) f (MeasurableEquiv.mulLeft₀ a ha.ne')
  simp only [MeasurableEquiv.coe_mulLeft₀] at h
  rw [← h, Real.map_volume_mul_left ha.ne', lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul ha.le, abs_inv, abs_of_pos ha, mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one,
        one_mul]

theorem moment3 {s : ℝ} (hs : 0 < s) :
    ∫⁻ a in Set.Ioi (0 : ℝ), ENNReal.ofReal (a ^ 3 * Real.exp
        (-(s * a ^ 2))) = ENNReal.ofReal (1 / (2 * s ^ 2)) := by
  have hint := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := 3) (b :=
      s) (by norm_num) (by norm_num) hs
  have hval := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 3) (b :=
      s) (by norm_num) (by norm_num) hs
  have hcongr : Set.EqOn (fun a : ℝ => a ^ (3 : ℝ) * Real.exp (-s * a ^ (2 : ℝ)))
      (fun a => a ^ 3 * Real.exp (-(s * a ^ 2))) (Set.Ioi 0) := by
    intro a _
    simp only
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast, neg_mul]
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.congr_fun hcongr measurableSet_Ioi)]
  · congr 1
    rw [← setIntegral_congr_fun measurableSet_Ioi hcongr, hval]
    rw [show (-(3 + 1) / 2 : ℝ) = -2
        by norm_num, show ((3 : ℝ) + 1) / 2 = 2 by norm_num, Real.Gamma_two,
      Real.rpow_neg hs.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast; field_simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    have : 0 < a := ha
    positivity

end D4Packing.Scalar
