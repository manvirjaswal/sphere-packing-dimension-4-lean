/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.FAtZero

/-!
# `F` as an expectation over the triangle, and (2.4) from a pointwise inequality

As in Appendix A.1, with `h² = 1 + a` and `t² = 1 − a − z`, the function `F(a, b, c, d)` of (2.1)
is `𝔼 Ψ_a(z)` on the region `0 ≤ a ≤ b ≤ c ≤ d ≤ 1`, `a < 1`, where
`z = T₃(1−u²) + T₄(u²−v²) + T₅v²` and `Ψ_a(z) = 1 − (6A/π²) ω_a(z) + ((A−8)/(8π)) W(a) θ_a(z)`,
with `ω_a(z) = ∫₀¹ λ²/(1+a+λ²(1−a−z))² dλ`, `θ_a(z) = (1−a−z)^(−3/2)` and
`W(a) = w(h)/h = K₁(2√(1+a))/√(1+a)`. Consequently (2.4) follows from the pointwise inequality
`Ψ₀(z) ≤ Ψ_a(z)` for `0 < a < 1` and `0 ≤ z ≤ L₃(a)`. The argument `z` is clamped to `[0, L₃(a)]`,
which does not change it on the triangle, so that the integrands are continuous on `ℝ²`.
-/

namespace D4Packing.Scalar

open Real D4Packing.CellBounds D4Packing.PackingBounds

/-- `ω_a(z) = ∫₀¹ λ²/(1 + a + λ²(1 − a − z))² dλ`. -/
noncomputable def omgA (a z : ℝ) : ℝ := ∫ l in (0 : ℝ)..1, l ^ 2 / (1 + a + l ^ 2 * (1 - a - z)) ^ 2
/-- `θ_a(z) = (1 − a − z)^(−3/2)`, that is `t⁻³`. -/
noncomputable def thtA (a z : ℝ) : ℝ := 1 / (1 - a - z) ^ (3 / 2 : ℝ)
/-- `W(a) = w(h)/h = K₁(2√(1+a))/√(1+a)`, with `h = √(1+a)`. -/
noncomputable def WA (a : ℝ) : ℝ := K1 (2 * √(1 + a)) / √(1 + a)
/-- The integrand of `F` as a function of `z`:
`Ψ_a(z) = 1 − (6A/π²) ω_a(z) + ((A−8)/(8π)) W(a) θ_a(z)`. -/
noncomputable def PsiA (a z : ℝ) : ℝ :=
  1 - 6 * Acst / π ^ 2 * omgA a z + (Acst - 8) / (8 * π) * WA a * thtA a z
/-- `y` clamped to the interval `[0, L₃(a)]`. -/
noncomputable def clampA (a y : ℝ) : ℝ := max 0 (min y (Lm 3 a))

theorem Lm3_val (a : ℝ) : Lm 3 a = 2 * (1 - a) / (3 - a) := by
  unfold Lm; congr 1; push_cast; ring

theorem Lm3_le {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1) : Lm 3 b ≤ Lm 3 a := by
  rw [Lm3_val, Lm3_val, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem Lm3_nonneg {a : ℝ} (ha : a ≤ 1) : 0 ≤ Lm 3 a := by
  rw [Lm3_val]; apply div_nonneg <;> linarith

/-- `1 − a − L₃(a) = (1−a)²/(3−a) > 0` for `a < 1`. -/
theorem gapA {a : ℝ} (ha1 : a < 1) : 0 < 1 - a - Lm 3 a := by
  rw [Lm3_val]
  have h3 : 0 < 3 - a := by linarith
  have e : 1 - a - 2 * (1 - a) / (3 - a) = (1 - a) ^ 2 / (3 - a) := by field_simp; ring
  rw [e]
  have : 0 < 1 - a := by linarith
  positivity

theorem clampA_mem {a : ℝ} (ha : a ≤ 1) (y : ℝ) : 0 ≤ clampA a y ∧ clampA a y ≤ Lm 3 a := by
  unfold clampA; constructor
  · exact le_max_left _ _
  · exact max_le (Lm3_nonneg ha) (min_le_right _ _)

theorem clampA_of {a y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ Lm 3 a) : clampA a y = y := by
  unfold clampA; rw [min_eq_left h1, max_eq_right h0]

theorem clampA_cont (a : ℝ) : Continuous (clampA a) := by unfold clampA; fun_prop

theorem zf_le_T3 {T3 T4 T5 : ℝ} (h : Tord T3 T4 T5) {u v : ℝ} (hT :
    InTri u v) : zf T3 T4 T5 u v ≤ T3 := by
  obtain ⟨hv, hvu, hu⟩ := hT
  have e2 : 0 ≤ u ^ 2 - v ^ 2 := by nlinarith
  have e3 : 0 ≤ v ^ 2 := sq_nonneg v
  unfold zf
  nlinarith [mul_le_mul_of_nonneg_right h.h43 e2, mul_le_mul_of_nonneg_right (h.h54.trans h.h43) e3]

/-- The denominators stay positive on the clamped range. -/
theorem den_clampA {a : ℝ} (_ha0 : 0 ≤ a) (ha1 : a < 1) (y : ℝ) : 0 < 1 - a - clampA a y := by
  have := (clampA_mem ha1.le y).2
  have := gapA ha1
  linarith

theorem omgA_clamp_cont {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {g : ℝ → ℝ → ℝ}
    (hg : Continuous (Function.uncurry g)) :
    Continuous (Function.uncurry fun u v => omgA a (clampA a (g u v))) := by
  unfold omgA
  have hc : Continuous fun p : ℝ × ℝ => clampA a (g p.1 p.2) := (clampA_cont a).comp hg
  have : Continuous (Function.uncurry fun (p : ℝ × ℝ) (l : ℝ) =>
      l ^ 2 / (1 + a + l ^ 2 * (1 - a - clampA a (g p.1 p.2))) ^ 2) := by
    apply Continuous.div (by fun_prop)
    · exact ((continuous_const.add ((continuous_snd.pow 2).mul
        (continuous_const.sub (hc.comp continuous_fst)))).pow 2)
    · intro q
      have := den_clampA ha0 ha1 (g q.1.1 q.1.2)
      have : 0 < 1 + a + q.2 ^ 2 * (1 - a - clampA a
          (g q.1.1 q.1.2)) := by nlinarith [sq_nonneg q.2]
      positivity
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' this 0 1

theorem thtA_clamp_cont {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {g : ℝ → ℝ → ℝ}
    (hg : Continuous (Function.uncurry g)) :
    Continuous (Function.uncurry fun u v => thtA a (clampA a (g u v))) := by
  unfold thtA
  have hc : Continuous fun p : ℝ × ℝ => clampA a (g p.1 p.2) := (clampA_cont a).comp hg
  apply Continuous.div continuous_const
  · exact (continuous_const.sub hc).rpow_const (fun _ => Or.inr (by norm_num))
  · intro q
    have := den_clampA ha0 ha1 (g q.1 q.2)
    positivity

theorem PsiA_clamp_cont {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {g : ℝ → ℝ → ℝ}
    (hg : Continuous (Function.uncurry g)) :
    Continuous (Function.uncurry fun u v => PsiA a (clampA a (g u v))) := by
  unfold PsiA
  have h1 := omgA_clamp_cont ha0 ha1 hg
  have h2 := thtA_clamp_cont ha0 ha1 hg
  exact (continuous_const.sub (continuous_const.mul h1)).add (continuous_const.mul h2)

/-- On the region, `F(a, b, c, d) = 𝔼 Ψ_a(z)`: the form of (2.1) behind (A.2). -/
theorem Fabcd_gen {a b c d : ℝ} (hR : Region a b c d) :
    Fabcd a b c d = Etri (fun u v => PsiA a (clampA a (zf (Lm 3 b) (Lm 4 c) (Lm 5 d) u v))) := by
  obtain ⟨ha0, hab, hbc, hcd, hd1, ha1⟩ := hR
  have hb : 0 ≤ b := ha0.trans hab
  have hT := Tord_of hb hbc hcd hd1
  have h3 : Lm 3 b ≤ Lm 3 a := Lm3_le hab (hbc.trans (hcd.trans hd1))
  unfold Fabcd Fs
  have hs : √(1 + a) ^ 2 = 1 + a := Real.sq_sqrt (by linarith)
  rw [hs]
  have ht : ∀ u v : ℝ, 2 - Lm 3 b - (1 + a) + (2 - Lm 4 c - (2 - Lm 3 b)) * u ^ 2
      + (2 - Lm 5 d - (2 - Lm 4 c)) * v ^ 2 = 1 - a - zf (Lm 3 b) (Lm 4 c) (Lm 5 d) u v := by
    intro u v; unfold zf; ring
  simp_rw [ht]
  set T3 := Lm 3 b; set T4 := Lm 4 c; set T5 := Lm 5 d
  have hz : ∀ u v, InTri u v → clampA a (zf T3 T4 T5 u v) = zf T3 T4 T5 u v := fun u v h =>
    clampA_of (zf_range hT h).1 ((zf_le_T3 hT h).trans h3)
  have hpos : ∀ u v, InTri u v → 0 < 1 - a - zf T3 T4 T5 u v := fun u v h => by
    have := (zf_le_T3 hT h).trans h3; have := gapA ha1; linarith
  have e1 : Etri (fun u v => ∫ l in (0 : ℝ)..1,
      l ^ 2 / (1 + a + l ^ 2 * √(1 - a - zf T3 T4 T5 u v) ^ 2) ^ 2) =
      Etri (fun u v => omgA a (clampA a (zf T3 T4 T5 u v))) := by
    apply Etri_congr
    intro u v h
    rw [hz u v h, Real.sq_sqrt (hpos u v h).le]
    rfl
  have e2 : Etri (fun u v => √(1 - a - zf T3 T4 T5 u v) ^ (-3 : ℤ)) =
      Etri (fun u v => thtA a (clampA a (zf T3 T4 T5 u v))) := by
    apply Etri_congr
    intro u v h
    rw [hz u v h, sqrt_zpow_neg_three (hpos u v h)]
    rfl
  rw [e1, e2]
  have h1 := omgA_clamp_cont ha0 ha1 (zf_cont T3 T4 T5)
  have h2 := thtA_clamp_cont ha0 ha1 (zf_cont T3 T4 T5)
  have c0 : Continuous (Function.uncurry fun (_ : ℝ) (_ : ℝ) => (1 : ℝ)) := continuous_const
  have c3 : Continuous (Function.uncurry fun u v =>
      6 * Acst / π ^ 2 * omgA a (clampA a (zf T3 T4 T5 u v))) := by
    refine ((continuous_const (y := 6 * Acst / π ^ 2)).mul h1).congr ?_; intro p; rfl
  have c1 : Continuous (Function.uncurry fun u v =>
      (1 : ℝ) - 6 * Acst / π ^ 2 * omgA a (clampA a (zf T3 T4 T5 u v))) := by
    refine ((continuous_const (y := (1 : ℝ))).sub
      ((continuous_const (y := 6 * Acst / π ^ 2)).mul h1)).congr ?_; intro p; rfl
  have c2 : Continuous (Function.uncurry fun u v =>
      (Acst - 8) / (8 * π) * WA a * thtA a (clampA a (zf T3 T4 T5 u v))) := by
    refine ((continuous_const (y := (Acst - 8) / (8 * π) * WA a)).mul h2).congr ?_; intro p; rfl
  unfold PsiA
  rw [Etri_add c1 c2, Etri_sub c0 c3, Etri_const, Etri_smul, Etri_smul]
  unfold WA
  ring

/-- (2.4) from its pointwise form: if `Ψ₀(z) ≤ Ψ_a(z)` for `0 < a < 1` and `0 ≤ z ≤ L₃(a)`, then
`(F(a, b, c, d) − F(0, b, c, d))/a ≥ 0` on the region with `a > 0`. -/
theorem ineq24_of_pointwise (hpt : ∀ a z : ℝ,
    0 < a → a < 1 → 0 ≤ z → z ≤ Lm 3 a → PsiA 0 z ≤ PsiA a z) :
    ∀ a b c d, Region a b c d → 0 < a → 0 ≤ (Fabcd a b c d - Fabcd 0 b c d) / a := by
  intro a b c d hR ha
  obtain ⟨ha0, hab, hbc, hcd, hd1, ha1⟩ := hR
  have hb : 0 ≤ b := ha0.trans hab
  have hR0 : Region 0 b c d := ⟨le_rfl, hb, hbc, hcd, hd1, by norm_num⟩
  have hT := Tord_of hb hbc hcd hd1
  have h3 : Lm 3 b ≤ Lm 3 a := Lm3_le hab (hbc.trans (hcd.trans hd1))
  have h30 : Lm 3 a ≤ Lm 3 0 := Lm3_le ha0 ha1.le
  rw [Fabcd_gen ⟨ha0, hab, hbc, hcd, hd1, ha1⟩, Fabcd_gen hR0]
  apply div_nonneg _ ha.le
  rw [sub_nonneg]
  set T3 := Lm 3 b; set T4 := Lm 4 c; set T5 := Lm 5 d
  have e : Etri (fun u v => PsiA 0 (clampA 0 (zf T3 T4 T5 u v))) =
      Etri (fun u v => PsiA 0 (clampA a (zf T3 T4 T5 u v))) := by
    apply Etri_congr
    intro u v h
    have hz0 := (zf_range hT h).1
    have hz1 := (zf_le_T3 hT h).trans h3
    rw [clampA_of hz0 (hz1.trans h30), clampA_of hz0 hz1]
  rw [e]
  have hc0 : Continuous (Function.uncurry fun u v => PsiA 0 (clampA a (zf T3 T4 T5 u v))) := by
    -- `clampA a` maps into `[0, L₃(a)] ⊆ [0, L₃(0)]`, where `clampA 0` is the identity
    have hca : ∀ y, clampA 0 (clampA a y) = clampA a y := fun y =>
      clampA_of (clampA_mem ha1.le y).1 ((clampA_mem ha1.le y).2.trans h30)
    have hg : Continuous (Function.uncurry fun u v => clampA a (zf T3 T4 T5 u v)) :=
      (clampA_cont a).comp (zf_cont T3 T4 T5)
    have h' := PsiA_clamp_cont le_rfl (by norm_num : (0 : ℝ) < 1) hg
    refine h'.congr ?_
    intro p
    simp only [Function.uncurry]
    rw [hca]
  apply Etri_mono hc0 (PsiA_clamp_cont ha0 ha1 (zf_cont T3 T4 T5))
  intro u v h
  have hz0 := (zf_range hT h).1
  have hz1 := (zf_le_T3 hT h).trans h3
  rw [clampA_of hz0 hz1]
  exact hpt a _ ha ha1 hz0 hz1

end D4Packing.Scalar
