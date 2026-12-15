/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.LemmaA1
import D4Packing.Flags.Scalar.Tri

/-!
# `F` at `a = 0` as an expectation over the triangle

At `a = 0` the function `F` of (2.1) is `𝔼 Φ(z)`, with `z = T₃(1−u²) + T₄(u²−v²) + T₅v²`,
`T₃ = L₃(b)`, `T₄ = L₄(c)` and `T₅ = L₅(d)`: the form of `F(0, b, c, d)` behind (A.3), before the
expansion in powers of `z`. The integrand is written with `z` clamped to `[0, 2/3]`, which changes
nothing on the triangle and makes it continuous on `ℝ²`.
-/

namespace D4Packing.Scalar

open D4Packing.CellBounds Real intervalIntegral D4Packing.PackingBounds

/-- `z = T₃(1−u²) + T₄(u²−v²) + T₅v²`. -/
def zf (T3 T4 T5 u v : ℝ) : ℝ := T3 * (1 - u ^ 2) + T4 * (u ^ 2 - v ^ 2) + T5 * v ^ 2

/-- `y` clamped to the interval `[0, 2/3]`. -/
noncomputable def clamp (y : ℝ) : ℝ := max 0 (min y (2 / 3))

theorem clamp_cont : Continuous clamp := by unfold clamp; fun_prop

theorem clamp_mem (y : ℝ) : 0 ≤ clamp y ∧ clamp y ≤ 2 / 3 := by
  unfold clamp; constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_right _ _)

theorem clamp_of {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 2 / 3) : clamp y = y := by
  unfold clamp; rw [min_eq_left h1, max_eq_right h0]

/-- The order `0 ≤ T₅ ≤ T₄ ≤ T₃ ≤ 2/3` of Appendix A.1, which `T₃ = L₃(b)`, `T₄ = L₄(c)`,
`T₅ = L₅(d)` satisfy for `0 ≤ b ≤ c ≤ d ≤ 1` (`Tord_of`). -/
structure Tord (T3 T4 T5 : ℝ) : Prop where
  /-- `T₅ = L₅(d) ≥ 0`. -/
  h5 : 0 ≤ T5
  /-- `T₅ ≤ T₄`, as `L₅(χ) < L₄(χ)` and `L₄` is decreasing. -/
  h54 : T5 ≤ T4
  /-- `T₄ ≤ T₃`, as `L₄(χ) < L₃(χ)` and `L₃` is decreasing. -/
  h43 : T4 ≤ T3
  /-- `T₃ ≤ L₃(0) = 2/3`. -/
  h3 : T3 ≤ 2 / 3

theorem zf_range {T3 T4 T5 : ℝ} (h : Tord T3 T4 T5) {u v : ℝ} (hT : InTri u v) :
    0 ≤ zf T3 T4 T5 u v ∧ zf T3 T4 T5 u v ≤ 2 / 3 := by
  obtain ⟨hv, hvu, hu⟩ := hT
  have e1 : 0 ≤ 1 - u ^ 2 := by nlinarith
  have e2 : 0 ≤ u ^ 2 - v ^ 2 := by nlinarith
  have e3 : 0 ≤ v ^ 2 := sq_nonneg v
  unfold zf
  constructor
  · have := h.h5; have := h.h54; have := h.h43
    nlinarith [mul_nonneg (h.h5.trans (h.h54.trans h.h43)) e1, mul_nonneg (h.h5.trans h.h54) e2,
      mul_nonneg h.h5 e3]
  · have := h.h3
    nlinarith [mul_le_mul_of_nonneg_right h.h3 e1, mul_le_mul_of_nonneg_right (h.h43.trans h.h3) e2,
      mul_le_mul_of_nonneg_right (h.h54.trans (h.h43.trans h.h3)) e3]

theorem Tord_of {b c d : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d ≤ 1) :
    Tord (Lm 3 b) (Lm 4 c) (Lm 5 d) := by
  have hc0 : 0 ≤ c := hb.trans hbc
  have hd0 : 0 ≤ d := hc0.trans hcd
  have hc1 : c ≤ 1 := hcd.trans hd
  have hb1 : b ≤ 1 := hbc.trans hc1
  unfold Lm
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply div_nonneg <;> nlinarith
  · rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]; nlinarith [mul_nonneg hd0 hc0]
  · rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]; nlinarith [mul_nonneg hc0 hb]
  · rw [div_le_iff₀ (by nlinarith)]; nlinarith

theorem sqrt_zpow_neg_three {y : ℝ} (hy : 0 < y) : √y ^ (-3 : ℤ) = 1 / y ^ (3 / 2 : ℝ) := by
  have e : y ^ (3 / 2 : ℝ) = √y ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hy.le]; norm_num
  rw [e, zpow_neg, one_div]
  norm_cast

/-- The integrand `Φ(z)` of `F(0, b, c, d)`, with `z` clamped so that it is continuous on `ℝ²`. -/
noncomputable def PhiZ (T3 T4 T5 : ℝ) (u v : ℝ) : ℝ := Phi (clamp (zf T3 T4 T5 u v))

theorem omg_clamp_cont {g : ℝ → ℝ → ℝ} (hg : Continuous (Function.uncurry g)) :
    Continuous (Function.uncurry fun u v => omg (clamp (g u v))) := by
  unfold omg
  have hc : Continuous fun p : ℝ × ℝ => clamp (g p.1 p.2) := clamp_cont.comp hg
  have : Continuous (Function.uncurry fun (p : ℝ × ℝ) (l : ℝ) =>
      l ^ 2 / (1 + l ^ 2 * (1 - clamp (g p.1 p.2))) ^ 2) := by
    apply Continuous.div (by fun_prop)
    · exact ((continuous_const.add ((continuous_snd.pow 2).mul
        (continuous_const.sub (hc.comp continuous_fst)))).pow 2)
    · intro q
      have := (clamp_mem (g q.1.1 q.1.2)).2
      have : 0 < 1 + q.2 ^ 2 * (1 - clamp (g q.1.1 q.1.2)) := by nlinarith [sq_nonneg q.2]
      positivity
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' this 0 1

theorem tht_clamp_cont {g : ℝ → ℝ → ℝ} (hg : Continuous (Function.uncurry g)) :
    Continuous (Function.uncurry fun u v => tht (clamp (g u v))) := by
  unfold tht
  have hc : Continuous fun p : ℝ × ℝ => clamp (g p.1 p.2) := clamp_cont.comp hg
  apply Continuous.div continuous_const
  · exact (continuous_const.sub hc).rpow_const (fun _ => Or.inr (by norm_num))
  · intro q
    have := (clamp_mem (g q.1 q.2)).2
    have : 0 < 1 - clamp (g q.1 q.2) := by linarith
    positivity

theorem zf_cont (T3 T4 T5 : ℝ) : Continuous (Function.uncurry (zf T3 T4 T5)) := by
  unfold zf; fun_prop

theorem PhiZ_cont (T3 T4 T5 : ℝ) : Continuous (Function.uncurry (PhiZ T3 T4 T5)) := by
  unfold PhiZ Phi
  have h1 := omg_clamp_cont (zf_cont T3 T4 T5)
  have h2 := tht_clamp_cont (zf_cont T3 T4 T5)
  exact (continuous_const.sub (continuous_const.mul h1)).add (continuous_const.mul h2)

/-- At `a = 0`, `F(0, b, c, d) = 𝔼 Φ(z)`: the form of `F` behind (A.3). -/
theorem Fabcd_zero {b c d : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d ≤ 1) :
    Fabcd 0 b c d = Etri (PhiZ (Lm 3 b) (Lm 4 c) (Lm 5 d)) := by
  have hT := Tord_of hb hbc hcd hd
  unfold Fabcd Fs
  simp only [add_zero, Real.sqrt_one, mul_one, K1_two, one_pow]
  have ht : ∀ u v : ℝ, 2 - Lm 3 b - 1 + (2 - Lm 4 c - (2 - Lm 3 b)) * u ^ 2 + (2 - Lm 5 d -
      (2 - Lm 4 c)) * v ^ 2
      = 1 - zf (Lm 3 b) (Lm 4 c) (Lm 5 d) u v := by intro u v; unfold zf; ring
  simp_rw [ht]
  set T3 := Lm 3 b; set T4 := Lm 4 c; set T5 := Lm 5 d
  have hz : ∀ u v, InTri u v → clamp (zf T3 T4 T5 u v) = zf T3 T4 T5 u v := fun u v h =>
    clamp_of (zf_range hT h).1 (zf_range hT h).2
  have e1 : Etri (fun u v => ∫ l in (0 : ℝ)..1,
      l ^ 2 / (1 + l ^ 2 * √(1 - zf T3 T4 T5 u v) ^ 2) ^ 2) =
      Etri (fun u v => omg (clamp (zf T3 T4 T5 u v))) := by
    apply Etri_congr
    intro u v h
    rw [hz u v h]
    have := (zf_range hT h).2
    rw [Real.sq_sqrt (by linarith)]
    rfl
  have e2 : Etri (fun u v => √(1 - zf T3 T4 T5 u v) ^ (-3 : ℤ)) =
      Etri (fun u v => tht (clamp (zf T3 T4 T5 u v))) := by
    apply Etri_congr
    intro u v h
    rw [hz u v h]
    have := (zf_range hT h).2
    rw [sqrt_zpow_neg_three (by linarith)]
    rfl
  rw [e1, e2]
  have h1 := omg_clamp_cont (zf_cont T3 T4 T5)
  have h2 := tht_clamp_cont (zf_cont T3 T4 T5)
  have c0 : Continuous (Function.uncurry fun (_ : ℝ) (_ : ℝ) => (1 : ℝ)) := continuous_const
  have c3 : Continuous (Function.uncurry fun u v =>
      6 * Acst / π ^ 2 * omg (clamp (zf T3 T4 T5 u v))) := by
    refine ((continuous_const (y := 6 * Acst / π ^ 2)).mul h1).congr ?_; intro p; rfl
  have c1 : Continuous (Function.uncurry fun u v =>
      (1 : ℝ) - 6 * Acst / π ^ 2 * omg (clamp (zf T3 T4 T5 u v))) := by
    refine ((continuous_const (y := (1 : ℝ))).sub
        ((continuous_const (y := 6 * Acst / π ^ 2)).mul h1)).congr ?_; intro p; rfl
  have c2 : Continuous (Function.uncurry fun u v =>
      (Acst - 8) / (8 * π) * tht (clamp (zf T3 T4 T5 u v))) := by
    refine ((continuous_const (y := (Acst - 8) / (8 * π))).mul h2).congr ?_; intro p; rfl
  unfold PhiZ Phi
  rw [Etri_add c1 c2, Etri_sub c0 c3, Etri_const, Etri_smul, Etri_smul]

end D4Packing.Scalar
