/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.GaussianConeChamber
import D4Packing.Flags.Scalar.F0001Term
import D4Packing.Flags.Scalar.Ineq27FromF0001

/-!
# `F(0,0,0,1) ≥ 0`

At `(a, b, c, d) = (0, 0, 0, 1)`, `F = 1 − (6A/π²) I₁ + ((A−8)/(8π)) I₂` with `I₂ = 𝔼 t⁻³ = π` and
`I₁ = 𝔼 ∫₀¹ λ²/(1 + λ²t²)² dλ`. The substitution `(w₀, w₁, w₂, w₃) = (μ, μλ, μλu, μλv)` in the
integral of `e^(−q)` over the chamber, of Jacobian `μ³λ²`, done as three scalings in one variable,
a permutation of the coordinates and `∫₀^∞ μ³ e^(−sμ²) dμ = 1/(2s²)`, gives `I₁ ≤ 24 ν(K)`. So
`I₁ ≤ π²/48` and `F(0,0,0,1) ≥ 1 − A/8 + (A−8)/8 = 0`.
-/

namespace D4Packing.Scalar

open MeasureTheory Real D4Packing.CellBounds D4Packing.PackingBounds

/-- `e^(−x)`, as an extended nonnegative real number. -/
noncomputable def ee (x : ℝ) : ENNReal := ENNReal.ofReal (Real.exp (-x))

/-! ## Four iterated integrals and permutations -/

theorem meas_cons {n : ℕ} (a : ℝ) : Measurable (fun y : Fin n → ℝ =>
    (Fin.cons a y : Fin (n + 1) → ℝ)) := by
  apply measurable_pi_iff.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]; exact measurable_const
  · simp only [Fin.cons_succ]; exact measurable_pi_apply j

theorem lint4 (f : E4 → ENNReal) (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ a, ∫⁻ b, ∫⁻ c, ∫⁻ d, f ![a, b, c, d] := by
  rw [lint_split f hf]; congr 1; funext a
  rw [lint_split (n := 2) (fun y => f (Fin.cons a y)) (hf.comp (meas_cons a))]; congr 1; funext b
  rw [lint_split (n := 1) (fun y =>
      f (Fin.cons a (Fin.cons b y))) ((hf.comp (meas_cons a)).comp (meas_cons b))]
  congr 1; funext c
  rw [lint_one (fun y => f (Fin.cons a (Fin.cons b (Fin.cons c y))))]; congr 1; funext d
  congr 1; funext i; fin_cases i <;> rfl

theorem lint_perm (σ : Equiv.Perm (Fin 4)) (f : E4 → ENNReal) (hf : Measurable f) :
    ∫⁻ x, f (x ∘ σ) = ∫⁻ x, f x := by
  have hmp := mp_of_det (perm_det σ)
  rw [← hmp.lintegral_comp hf]
  congr 1; funext x; rw [perm_apply]

/-! ## The integrand before and after the substitution -/

/-- `e^(−q(w))` on the chamber and `0` outside, in the coordinates `w = (a, b, c, d)`. -/
noncomputable def g4 (a b c d : ℝ) : ENNReal :=
  if b ≤ a ∧ c ≤ b ∧ d ≤ c ∧ 0 ≤ d then ee (a ^ 2 + b ^ 2 / 3 + c ^ 2 / 6 + d ^ 2 / 2) else 0

/-- `s = 1 + λ²t²` with `t² = 1/3 + u²/6 + v²/2`. -/
noncomputable def sS (l u v : ℝ) : ℝ := 1 + l ^ 2 * (1 / 3 + u ^ 2 / 6 + v ^ 2 / 2)

theorem sS_pos (l u v : ℝ) : 0 < sS l u v := by unfold sS; positivity

/-- The domain `0 < λ ≤ 1`, `0 ≤ v ≤ u ≤ 1` of the substituted variables. -/
def Cnd (l u v : ℝ) : Prop := 0 < l ∧ l ≤ 1 ∧ u ≤ 1 ∧ v ≤ u ∧ 0 ≤ v

noncomputable instance (l u v : ℝ) : Decidable (Cnd l u v) := by unfold Cnd; infer_instance

/-- The substituted integrand `μ³λ² e^(−μ²s)` on `{μ > 0, 0 < λ ≤ 1, 0 ≤ v ≤ u ≤ 1}`, and `0`
outside. -/
noncomputable def Φ (a l u v : ℝ) : ENNReal :=
  if 0 < a ∧ Cnd l u v then ENNReal.ofReal (a ^ 3 * l ^ 2) * ee (a ^ 2 * sS l u v) else 0

theorem step0 : ∫⁻ w in Dch, ENNReal.ofReal (Real.exp
    (-qo w)) = ∫⁻ a, ∫⁻ b, ∫⁻ c, ∫⁻ d, g4 a b c d := by
  have hm : Measurable (Dch.indicator fun w => ENNReal.ofReal (Real.exp (-qo w))) :=
    (Measurable.ennreal_ofReal (Real.measurable_exp.comp qo_meas.neg)).indicator Dch_meas
  rw [← lintegral_indicator Dch_meas, lint4 _ hm]
  congr 1; funext a; congr 1; funext b; congr 1; funext c; congr 1; funext d
  simp only [Set.indicator, Dch, Set.mem_ofPred_eq, g4, ee, qo]
  simp

theorem step2 (a : ℝ) : ∫⁻ l, ∫⁻ u, ∫⁻ v, Φ a l u v ≤ ∫⁻ b, ∫⁻ c, ∫⁻ d, g4 a b c d := by
  rcases le_or_gt a 0 with ha | ha
  · have h0 : ∫⁻ l, ∫⁻ u, ∫⁻ v, Φ a l u v = 0 := by simp [Φ, not_lt.mpr ha]
    rw [h0]; exact zero_le
  refine le_trans ?_ (lint_scale _ ha).symm.le
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono; intro l
  dsimp only
  rcases le_or_gt l 0 with hl | hl
  · have h0 : ∫⁻ u, ∫⁻ v, Φ a l u v = 0 := by simp [Φ, Cnd, not_lt.mpr hl]
    rw [h0]; exact zero_le
  have hb : 0 < a * l := mul_pos ha hl
  rw [lint_scale (fun c => ∫⁻ d, g4 a (a * l) c d) hb]
  have hin : ∀ c, ∫⁻ d, g4 a (a * l) c d = ENNReal.ofReal (a * l) * ∫⁻ v, g4 a (a * l) c (a * l *
      v) :=
    fun c => lint_scale _ hb
  simp_rw [hin]
  simp_rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono; intro u
  dsimp only
  apply lintegral_mono; intro v
  dsimp only
  unfold Φ g4
  by_cases hc : Cnd l u v
  · obtain ⟨_, h1, h2, h3, h4⟩ := hc
    rw [ite_eq_left ⟨ha, hl, h1, h2, h3, h4⟩,
        ite_eq_left ⟨by nlinarith, by nlinarith, by nlinarith, mul_nonneg hb.le h4⟩]
    have e1 : ENNReal.ofReal (a ^ 3 * l ^ 2) =
        ENNReal.ofReal a * ENNReal.ofReal (a * l) * ENNReal.ofReal (a * l) := by
      rw [← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    have e2 : ee (a ^ 2 * sS l u v) =
        ee (a ^ 2 + (a * l) ^ 2 / 3 + (a * l * u) ^ 2 / 6 + (a * l * v) ^ 2 / 2) := by
      unfold sS; congr 1; ring
    rw [e1, e2]; apply le_of_eq; ring
  · rw [ite_eq_right (fun h => hc h.2)]; exact zero_le

/-- The relabeling `(μ, λ, u, v) ↦ (u, v, λ, μ)` of the coordinates. -/
def σ4 : Equiv.Perm (Fin 4) := ⟨![3, 2, 0, 1], ![2, 3, 1, 0], by decide, by decide⟩

theorem Φ_meas : Measurable (fun x : E4 => Φ (x 0) (x 1) (x 2) (x 3)) := by
  have hS : MeasurableSet {x : E4 | 0 < x 0 ∧ Cnd (x 1) (x 2) (x 3)} := by
    have e : {x : E4 | 0 < x 0 ∧ Cnd (x 1) (x 2) (x 3)} = {x | 0 < x 0} ∩ ({x | 0 < x 1} ∩
        ({x | x 1 ≤ 1} ∩
        ({x | x 2 ≤ 1} ∩ ({x | x 3 ≤ x 2} ∩ {x | 0 ≤ x 3})))) := by
      ext x; simp [Cnd]
    rw [e]
    exact (measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
      ((measurableSet_lt measurable_const (measurable_pi_apply 1)).inter
      ((measurableSet_le (measurable_pi_apply 1) measurable_const).inter
      ((measurableSet_le (measurable_pi_apply 2) measurable_const).inter
      ((measurableSet_le (measurable_pi_apply 3) (measurable_pi_apply 2)).inter
      (measurableSet_le measurable_const (measurable_pi_apply 3))))))
  unfold Φ
  refine Measurable.ite hS ?_ measurable_const
  unfold ee sS
  exact (Measurable.ennreal_ofReal (by fun_prop)).mul (Measurable.ennreal_ofReal (by fun_prop))

theorem step3 : ∫⁻ a, ∫⁻ l, ∫⁻ u, ∫⁻ v, Φ a l u v = ∫⁻ u, ∫⁻ v, ∫⁻ l, ∫⁻ a, Φ a l u v := by
  have h1 := lint4 _ Φ_meas
  have hσ : Measurable (fun x : E4 => Φ ((x ∘ σ4) 0) ((x ∘ σ4) 1) ((x ∘ σ4) 2) ((x ∘ σ4) 3)) :=
    Φ_meas.comp (by fun_prop)
  have h2 := lint4 _ hσ
  have h3 := lint_perm σ4 (fun x : E4 => Φ (x 0) (x 1) (x 2) (x 3)) Φ_meas
  exact h1.symm.trans (h3.symm.trans h2)

theorem step4 (l u v : ℝ) : ∫⁻ a, Φ a l u v =
    if Cnd l u v then ENNReal.ofReal (l ^ 2) * ENNReal.ofReal (1 / (2 * sS l u v ^ 2)) else 0 := by
  by_cases hc : Cnd l u v
  · rw [ite_eq_left hc]
    have e : ∀ a, Φ a l u v = (Set.Ioi 0).indicator
        (fun a =>
            ENNReal.ofReal (l ^ 2) * ENNReal.ofReal
            (a ^ 3 * Real.exp (-(sS l u v * a ^ 2)))) a := by
      intro a
      by_cases ha : 0 < a
      · rw [Set.indicator_of_mem (show a ∈ Set.Ioi 0 from ha)]
        unfold Φ ee
        rw [ite_eq_left ⟨ha, hc⟩, ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg ha.le 3) (sq_nonneg l)),
          ← ENNReal.ofReal_mul (sq_nonneg l)]
        congr 1
        rw [show a ^ 2 * sS l u v = sS l u v * a ^ 2 by ring]; ring
      · rw [Set.indicator_of_notMem (show a ∉ Set.Ioi 0 from ha)]
        unfold Φ; rw [ite_eq_right (fun h => ha h.1)]
    simp_rw [e]
    rw [lintegral_indicator measurableSet_Ioi, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      moment3 (sS_pos l u v)]
  · rw [ite_eq_right hc]
    have e : ∀ a, Φ a l u v = 0 := fun a => ite_eq_right (fun h => hc h.2)
    simp [e]

/-! ## `I₁` as an iterated Lebesgue integral -/

/-- The integrand `λ²/(1 + λ²t²)²` of `I₁`. -/
noncomputable def ψ (l u v : ℝ) : ℝ := l ^ 2 / sS l u v ^ 2

theorem ψ_nonneg (l u v : ℝ) : 0 ≤ ψ l u v := by unfold ψ; have := sS_pos l u v; positivity

/-- `I₁ = 𝔼 ω(z) = 𝔼 ∫₀¹ λ²/(1 + λ²t²)² dλ` at `(a, b, c, d) = (0, 0, 0, 1)`. -/
noncomputable def I1 : ℝ := Etri (fun u v => omg (clamp (zf (2 / 3) (1 / 2) 0 u v)))

theorem ofReal_setInt_le {s : Set ℝ} {f : ℝ → ℝ} (hs : MeasurableSet s) (hf : Continuous f)
    (h0 : ∀ x ∈ s, 0 ≤ f x) : ENNReal.ofReal (∫ x in s, f x) ≤ ∫⁻ x in s, ENNReal.ofReal (f x) := by
  rw [integral_eq_lintegral_of_nonneg_ae ((ae_restrict_iff' hs).mpr (ae_of_all _ h0))
      hf.aestronglyMeasurable]
  exact ENNReal.ofReal_toReal_le

theorem omg_F1 {u v : ℝ} (h : InTri u v) :
    omg (clamp (zf (2 / 3) (1 / 2) 0 u v)) = ∫ l in (0 : ℝ)..1, ψ l u v := by
  have hT : Tord (2 / 3) (1 / 2) 0 := ⟨le_rfl, by norm_num, by norm_num, le_rfl⟩
  have r := zf_range hT h
  rw [clamp_of r.1 r.2]
  unfold omg ψ sS zf
  congr 1; funext l; congr 2; ring

theorem omgF_cont : Continuous (Function.uncurry fun u v =>
    omg (clamp (zf (2 / 3) (1 / 2) 0 u v))) :=
  omg_clamp_cont (zf_cont _ _ _)

theorem omgF_nonneg (u v : ℝ) : 0 ≤ omg (clamp (zf (2 / 3) (1 / 2) 0 u v)) := by
  unfold omg
  apply intervalIntegral.integral_nonneg zero_le_one
  intro l _
  have := (clamp_mem (zf (2 / 3) (1 / 2) 0 u v)).2
  positivity

theorem ψ_cont (u v : ℝ) : Continuous (fun l => ψ l u v) := by
  unfold ψ
  exact Continuous.div (by fun_prop) (by unfold sS; fun_prop) (fun l =>
      (pow_pos (sS_pos l u v) 2).ne')

theorem step5 : ENNReal.ofReal I1 ≤
    2 * ∫⁻ u in Set.Ioc (0 : ℝ) 1, ∫⁻ v in Set.Ioc (0 : ℝ) u, ∫⁻ l in Set.Ioc (0 : ℝ) 1,
      ENNReal.ofReal (ψ l u v) := by
  have key : ENNReal.ofReal (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..u,
      omg (clamp (zf (2 / 3) (1 / 2) 0 u v))) ≤
      ∫⁻ u in Set.Ioc (0 : ℝ) 1, ∫⁻ v in Set.Ioc (0 : ℝ) u, ∫⁻ l in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (ψ l u v) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine le_trans (ofReal_setInt_le measurableSet_Ioc (cont_inner omgF_cont) ?_) ?_
    · intro u hu
      exact intervalIntegral.integral_nonneg hu.1.le (fun v _ => omgF_nonneg u v)
    refine setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ fun u hu => ?_)
    rw [intervalIntegral.integral_of_le hu.1.le]
    have hc : Continuous (fun v => omg (clamp (zf (2 / 3) (1 / 2) 0 u v))) :=
      omgF_cont.uncurry_left u
    refine le_trans (ofReal_setInt_le measurableSet_Ioc hc (fun v _ => omgF_nonneg u v)) ?_
    refine setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ fun v hv => ?_)
    rw [omg_F1 ⟨hv.1.le, hv.2, hu.2⟩, intervalIntegral.integral_of_le zero_le_one]
    exact ofReal_setInt_le measurableSet_Ioc (ψ_cont u v) (fun l _ => ψ_nonneg l u v)
  unfold I1 Etri
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  exact mul_le_mul_of_nonneg_left key (by norm_num)

theorem ψ_eq (l u v : ℝ) : ENNReal.ofReal (ψ l u v) =
    2 * (ENNReal.ofReal (l ^ 2) * ENNReal.ofReal (1 / (2 * sS l u v ^ 2))) := by
  rw [← ENNReal.ofReal_mul (sq_nonneg l), show (2 : ENNReal) = ENNReal.ofReal 2 by simp,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; unfold ψ; have := sS_pos l u v; field_simp

theorem step6 :
    ∫⁻ u in Set.Ioc (0 : ℝ) 1, ∫⁻ v in Set.Ioc (0 : ℝ) u, ∫⁻ l in Set.Ioc (0 :
        ℝ) 1, ENNReal.ofReal (ψ l u v) ≤
      2 * ∫⁻ u, ∫⁻ v, ∫⁻ l, ∫⁻ a, Φ a l u v := by
  have L1 : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) u,
      ∫⁻ l in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (ψ l u v) ≤ 2 * ∫⁻ l, ∫⁻ a, Φ a l u v := by
    intro u hu v hv
    rw [← lintegral_const_mul' _ _ (by norm_num : (2 : ENNReal) ≠ ⊤)]
    refine le_trans ?_ (setLIntegral_le_lintegral (Set.Ioc (0 : ℝ) 1) _)
    refine setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ fun l hl => ?_)
    rw [step4, ite_eq_left ⟨hl.1, hl.2, hu.2, hv.2, hv.1.le⟩, ψ_eq]
  have L2 : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      ∫⁻ v in Set.Ioc (0 : ℝ) u, ∫⁻ l in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (ψ l u v) ≤
        2 * ∫⁻ v, ∫⁻ l, ∫⁻ a, Φ a l u v := by
    intro u hu
    rw [← lintegral_const_mul' _ _ (by norm_num : (2 : ENNReal) ≠ ⊤)]
    refine le_trans ?_ (setLIntegral_le_lintegral (Set.Ioc (0 : ℝ) u) _)
    exact setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ fun v hv => L1 u hu v hv)
  rw [← lintegral_const_mul' _ _ (by norm_num : (2 : ENNReal) ≠ ⊤)]
  refine le_trans ?_ (setLIntegral_le_lintegral (Set.Ioc (0 : ℝ) 1) _)
  exact setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ fun u hu => L2 u hu)

/-- `I₁ ≤ π²/48`, from `I₁ ≤ 24 ν(K)` and `1152 ν(K) ≤ π²`. -/
theorem I1_le : 48 * I1 ≤ π ^ 2 := by
  have hD : ∫⁻ u, ∫⁻ v, ∫⁻ l, ∫⁻ a, Φ a l u v ≤ ∫⁻ w in Dch, ENNReal.ofReal (Real.exp (-qo w)) := by
    rw [← step3, step0]; exact lintegral_mono step2
  have hK : ∫⁻ w in Dch, ENNReal.ofReal (Real.exp (-qo w)) = 6 * gν Kc := by
    rw [gν_Kc, ← mul_assoc, show (6 : ENNReal) = ENNReal.ofReal 6 by simp,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have h1 : ENNReal.ofReal I1 ≤ 24 * gν Kc := by
    refine le_trans step5 (le_trans (mul_le_mul_of_nonneg_left step6 (by norm_num)) ?_)
    calc _ ≤ 2 * (2 * (6 * gν Kc)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hD.trans hK.le)
              (by norm_num)) (by norm_num)
      _ = 24 * gν Kc := by ring
  have h2 : ENNReal.ofReal (48 * I1) ≤ ENNReal.ofReal (π ^ 2) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    calc _ ≤ 48 * (24 * gν Kc) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 1152 * gν Kc := by ring
      _ ≤ _ := cone_bound
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2

/-- The statement `F1nonneg`, `F(0,0,0,1) ≥ 0`: `F(0,0,0,1) = 1 − (6A/π²) I₁ + (A−8)/8` and
`I₁ ≤ π²/48`. -/
theorem F0001_nonneg : F1nonneg := by
  unfold F1nonneg
  rw [Fabcd_zero (b := 0) (c := 0) (d := 1) le_rfl le_rfl zero_le_one le_rfl, L3_zero, L4_zero,
      L5_one]
  have hω := omgF_cont
  have hθ := tht_clamp_cont (zf_cont (2 / 3) (1 / 2) 0)
  have c1 : Continuous (Function.uncurry fun u v : ℝ =>
      1 - 6 * Acst / π ^ 2 * omg (clamp (zf (2 / 3) (1 / 2) 0 u v))) :=
    continuous_const.sub (continuous_const.mul hω)
  have c2 : Continuous (Function.uncurry fun u v : ℝ =>
      (Acst - 8) / (8 * π) * tht (clamp (zf (2 / 3) (1 / 2) 0 u v))) := continuous_const.mul hθ
  have c3 : Continuous (Function.uncurry fun u v : ℝ =>
      6 * Acst / π ^ 2 * omg (clamp (zf (2 / 3) (1 / 2) 0 u v))) := continuous_const.mul hω
  have c0 : Continuous (Function.uncurry fun _ _ : ℝ => (1 : ℝ)) := continuous_const
  have hE : Etri (PhiZ (2 / 3) (1 / 2) 0) =
      1 - 6 * Acst / π ^ 2 * I1 + (Acst - 8) / (8 * π) * π := by
    unfold PhiZ Phi
    rw [Etri_add c1 c2, Etri_sub c0 c3, Etri_const, Etri_smul, Etri_smul, Etri_tht_F1]
    rfl
  rw [hE]
  have hπ : 0 < π := pi_pos
  have hI := I1_le
  have e1 : (Acst - 8) / (8 * π) * π = (Acst - 8) / 8 := by field_simp
  have e2 : 6 * Acst / π ^ 2 * I1 ≤ Acst / 8 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    unfold Acst; nlinarith
  rw [e1]; linarith

end D4Packing.Scalar
