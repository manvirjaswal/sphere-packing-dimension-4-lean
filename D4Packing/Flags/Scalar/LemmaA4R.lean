/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq24
import D4Packing.Flags.Scalar.AffinePowerIntegral

/-!
# Lemma A.4 for the quotient `𝓡`

Under `𝔼` the variables `y = 1 − u²` and `ω = v/u` are independent and uniform, so that `𝔼` is an
iterated integral over `s = u² = 1 − y` and `ω`, and `𝔼[zʲ | ω] = T₃ʲ S_j(r)/(j+1)` (Appendix A.3).
With this, the bound `𝓡 ≥ ∫₀¹ 𝓡_* dω` of Lemma A.4, multiplied by `a`, with the exact constants `π`,
`A` and the weight `P_w` of Lemma A.2. It is used for (2.5).
-/

namespace D4Packing.Scalar

open D4Packing.CellBounds MeasureTheory intervalIntegral Finset Real D4Packing.PackingBounds

theorem swap01 (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f)) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f x y = ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, f x y := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  apply MeasureTheory.integral_integral_swap
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

/-- `rT₃ = T₄(1−ω²) + T₅ω²`, the second endpoint of the segment of `z` at fixed `ω`. -/
noncomputable def Rw (T4 T5 ω : ℝ) : ℝ := T4 * (1 - ω ^ 2) + T5 * ω ^ 2

/-- For continuous `g`, `𝔼 g(z) = ∫₀¹ ∫₀¹ g(T₃(1−s) + rT₃ s) ds dω`, since `y = 1 − u² = 1 − s` and
`ω = v/u` are independent and uniform under `𝔼` (Appendix A.3). -/
theorem tri_moment (g : ℝ → ℝ) (hg : Continuous g) (T3 T4 T5 : ℝ) :
    Etri (fun u v => g (zf T3 T4 T5 u v)) =
      ∫ ω in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, g (T3 * (1 - s) + Rw T4 T5 ω * s) := by
  unfold Etri
  -- the substitution `v = uω`
  have hin : ∀ u : ℝ, ∫ v in (0 : ℝ)..u, g (zf T3 T4 T5 u v) =
      u * ∫ ω in (0 : ℝ)..1, g (zf T3 T4 T5 u (u * ω)) := by
    intro u
    have := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (fun v => g (zf T3 T4 T5 u v)) u
    simp only [mul_zero, mul_one, smul_eq_mul] at this
    exact this.symm
  simp_rw [hin]
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [← intervalIntegral.integral_const_mul]
  have hc : Continuous (Function.uncurry fun u ω : ℝ => 2 * (u * g (zf T3 T4 T5 u (u * ω)))) := by
    unfold zf; fun_prop
  rw [swap01 _ hc]
  apply intervalIntegral.integral_congr
  intro ω _
  simp only
  -- the substitution `s = u²`
  have e : ∀ u : ℝ, 2 * (u * g (zf T3 T4 T5 u (u * ω))) =
      ((fun s => g (T3 * (1 - s) + Rw T4 T5 ω * s)) ∘ (fun x => x ^ 2)) u * (2 * u) := by
    intro u; simp only [Function.comp, zf, Rw]; ring_nf
  simp_rw [e]
  rw [intervalIntegral.integral_comp_mul_deriv (f := fun x => x ^ 2) (f' := fun x => 2 * x)]
  · norm_num
  · intro x _; simpa using (hasDerivAt_pow 2 x)
  · exact (continuous_const.mul continuous_id).continuousOn
  · unfold Rw; fun_prop

/-- The conditional moment `𝔼[zʲ | ω] = (Σ_{k≤j} T₃^(j−k) (rT₃)ᵏ)/(j+1)`, from `T₃` and `rT₃`. -/
noncomputable def Mj (T R : ℝ) (j : ℕ) : ℝ := (∑ k ∈ range (j + 1), T ^ (j - k) * R ^ k) / (j + 1)

/-- `K_j(a) = Σ_{i ≤ 42−j} α_ij (1 − Bⁱ) + Z_j (B² P_w(a)/Bʲ − 1)` with `B = 1 − a`, the coefficient
of `𝔼[zʲ | ω]` in `a 𝓡_*`. -/
noncomputable def KR (a : ℝ) (j : ℕ) : ℝ :=
  6 * Acst / π ^ 2 * ∑ i ∈ range (43 - j), (alphaQ i j : ℝ) * (1 - (1 - a) ^ i)
    + (Acst - 8) / (8 * π) * cR j * ((1 - a) ^ 2 * bern coW a / (1 - a) ^ j - 1)

/-- `Ψ_a(z) − Ψ₀(z) ≥ Σ_{j≤42} K_j(a) zʲ − a ε₂` for `0 ≤ z ≤ L₃(a)`: the bound of the proof of
Lemma A.4 at a fixed value of `z`. -/
theorem psi_diff_ge_Pw {a z : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hz0 : 0 ≤ z) (hz1 : z ≤ Lm 3 a) :
    ∑ j ∈ range 43, KR a j * z ^ j - a * eps2Q ≤ PsiA a z - PsiA 0 z := by
  have hT : 1 / 4 ≤ a ∨ (1 - a) ^ 3 ≤ (1 - a) ^ 2 * bern coW a := by
    rcases le_or_gt (1 / 4) a with h | h
    · exact Or.inl h
    · right
      have := Pw_low ha0.le h.le
      have hB : 0 ≤ (1 - a) ^ 2 := sq_nonneg _
      calc (1 - a) ^ 3 = (1 - a) ^ 2 * (1 - a) := by ring
        _ ≤ (1 - a) ^ 2 * bern coW a := mul_le_mul_of_nonneg_left this hB
  have h := psi_diff_ge (P := bern coW a) ha0 ha1 hz0 hz1 (hW_Pw ha0.le ha1) hT
  refine le_trans (le_of_eq ?_) h
  congr 1
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold KR
  generalize (∑ i ∈ range (43 - j), (alphaQ i j : ℝ) * (1 - (1 - a) ^ i)) = S
  have hB : (1 - a) ^ j ≠ 0 := pow_ne_zero _ (by linarith)
  rw [div_pow]
  field_simp

/-- **Lemma A.4** for `𝓡`: `𝓡 ≥ ∫₀¹ 𝓡_* dω`. (Here multiplied by `a`:
`F(a,b,c,d) − F(0,b,c,d) ≥ ∫₀¹ [Σ_{j≤42} K_j(a) 𝔼[zʲ | ω] − a ε₂] dω`.) -/
theorem R_ge {a b c d : ℝ} (hR : Region a b c d) (ha : 0 < a) :
    ∫ ω in (0 : ℝ)..1, (∑ j ∈ range 43, KR a j * Mj (Lm 3 b) (Rw (Lm 4 c) (Lm 5 d) ω) j - a * eps2Q)
      ≤ Fabcd a b c d - Fabcd 0 b c d := by
  obtain ⟨ha0, hab, hbc, hcd, hd1, ha1⟩ := hR
  have hb : 0 ≤ b := ha0.trans hab
  have hR0 : Region 0 b c d := ⟨le_rfl, hb, hbc, hcd, hd1, by norm_num⟩
  have hT := Tord_of hb hbc hcd hd1
  have h3 : Lm 3 b ≤ Lm 3 a := Lm3_le hab (hbc.trans (hcd.trans hd1))
  have h30 : Lm 3 a ≤ Lm 3 0 := Lm3_le ha0 ha1.le
  rw [Fabcd_gen ⟨ha0, hab, hbc, hcd, hd1, ha1⟩, Fabcd_gen hR0]
  set T3 := Lm 3 b; set T4 := Lm 4 c; set T5 := Lm 5 d
  -- the lower bound of `Ψ_a(z) − Ψ₀(z)` at a fixed value of `z`
  set g : ℝ → ℝ := fun z => ∑ j ∈ range 43, KR a j * z ^ j - a * eps2Q with hgdef
  have hgc : Continuous g := by rw [hgdef]; fun_prop
  have hlow : ∫ ω in (0 : ℝ)..1, (∑ j ∈ range 43, KR a j * Mj T3 (Rw T4 T5 ω) j - a * eps2Q) =
      Etri (fun u v => g (zf T3 T4 T5 u v)) := by
    rw [tri_moment g hgc]
    apply intervalIntegral.integral_congr
    intro ω _
    simp only [hgdef]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_finsetSum,
        intervalIntegral.integral_const]
    · congr 1
      · apply sum_congr rfl
        intro j _
        rw [intervalIntegral.integral_const_mul, int_lin_pow]
        unfold Mj; ring
      · simp
    · intro j _; apply Continuous.intervalIntegrable; fun_prop
    · apply Continuous.intervalIntegrable; fun_prop
    · apply Continuous.intervalIntegrable; fun_prop
  rw [hlow]
  have e : Etri (fun u v => PsiA 0 (clampA 0 (zf T3 T4 T5 u v))) =
      Etri (fun u v => PsiA 0 (clampA a (zf T3 T4 T5 u v))) := by
    apply Etri_congr
    intro u v h
    have hz0 := (zf_range hT h).1
    have hz1 := (zf_le_T3 hT h).trans h3
    rw [clampA_of hz0 (hz1.trans h30), clampA_of hz0 hz1]
  rw [e]
  have hc0 : Continuous (Function.uncurry fun u v => PsiA 0 (clampA a (zf T3 T4 T5 u v))) := by
    have hca : ∀ y, clampA 0 (clampA a y) = clampA a y := fun y =>
      clampA_of (clampA_mem ha1.le y).1 ((clampA_mem ha1.le y).2.trans h30)
    have hg : Continuous (Function.uncurry fun u v => clampA a (zf T3 T4 T5 u v)) :=
      (clampA_cont a).comp (zf_cont T3 T4 T5)
    have h' := PsiA_clamp_cont le_rfl (by norm_num : (0 : ℝ) < 1) hg
    refine h'.congr ?_
    intro p
    simp only [Function.uncurry]
    rw [hca]
  have ha' := PsiA_clamp_cont ha0 ha1 (zf_cont T3 T4 T5)
  rw [← Etri_sub ha' hc0]
  refine Etri_mono ?_ ?_ ?_
  · exact hgc.comp (zf_cont T3 T4 T5)
  · exact ha'.sub hc0
  intro u v h
  have hz0 := (zf_range hT h).1
  have hz1 := (zf_le_T3 hT h).trans h3
  show g _ ≤ _
  rw [clampA_of hz0 hz1]
  exact psi_diff_ge_Pw ha ha1 hz0 hz1

end D4Packing.Scalar
