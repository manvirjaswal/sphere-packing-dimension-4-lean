/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq25PolyEBound
import D4Packing.Flags.Scalar.Assemble

/-!
# (2.5) from the integral test

By Lemmas A.3 and A.4, (2.5) follows from `∫₀¹ V(η(ω), ξ, B) dω ≥ 0` for every continuous `η` with
`0 ≤ η(ω) ≤ 1 − ϑω²`, where `V` is the second integrand of Appendix A.3 with the certificate
package's rounded coefficients, multiplied by the clearing factor `(2+B)⁴⁴(2+B+Bξ)⁴²`, as a
polynomial in `(η, ξ, B)`.
-/

namespace D4Packing.Scalar

open D4Packing.CellBounds MeasureTheory intervalIntegral Finset Real Dep D4Packing.PackingBounds

/-- The certificate package's cleared second integrand of Appendix A.3 in `(η, ξ, B)`:
`(2+B+Bξ)⁴² E(η(2+B)/(2+B+Bξ), ξ, B)`, where `E` is the polynomial in `(r, ξ, B)`. -/
noncomputable def Vdep (η ξ B : ℝ) : ℝ :=
  (2 + B + B * ξ) ^ 42 * Edep (Dep.termsB 42) (η * (2 + B) / (2 + B + B * ξ)) ξ B

/-- The conclusion of the integral test of Appendix A.5 for the second integral:
`∫₀¹ V(η(ω), ξ, B) dω ≥ 0` for every continuous `η` with `0 ≤ η(ω) ≤ 1 − ϑω²`,
`ϑ = Bξ/(2+B+2Bξ)`. -/
def VPos : Prop := ∀ ξ B : ℝ, 0 ≤ ξ → ξ ≤ 1 → 0 ≤ B → B ≤ 1 → ∀ η : ℝ → ℝ, Continuous η →
  (∀ ω, 0 ≤ ω → ω ≤ 1 → 0 ≤ η ω ∧ η ω ≤ 1 - B * ξ / (2 + B + 2 * B * ξ) * ω ^ 2) →
  0 ≤ ∫ ω in (0 : ℝ)..1, Vdep (η ω) ξ B

theorem Edep_cont (ξ B : ℝ) {f : ℝ → ℝ} (hf : Continuous f) : ∀ ts : List Term,
    Continuous fun ω => Edep ts (f ω) ξ B
  | [] => by simp only [Edep_nil]; exact continuous_const
  | t :: ts => by
    simp only [Edep_cons]
    have := Edep_cont ξ B hf ts
    unfold Sr
    fun_prop

/-- By Lemma A.4, the integral over `ω` of the second integrand of Appendix A.3 is at most `2 − T₃`
times the right side of (2.5) minus its left side. -/
theorem I5_le {a b c d : ℝ} (hR : Region a b c d) (ha : 0 < a) (hb : 0 < b) :
    ∫ ω in (0 : ℝ)..1, I5 a (Lm 3 b) (Rw (Lm 4 c) (Lm 5 d) ω) ≤
      (2 - Lm 3 b) * (pm 3 b * (1 + b - a) * ((Fabcd a b c d - Fabcd 0 b c d) / a) +
        (Fabcd 0 b c d - Fabcd 0 0 c d) / b - Cfun b) := by
  have h1 := R_ge hR ha
  obtain ⟨ha0, hab, hbc, hcd, hd1, ha1⟩ := hR
  have h2 := J_ge hb hbc hcd hd1
  have hb1 : b ≤ 1 := hbc.trans (hcd.trans hd1)
  have hT2 : 0 < 2 - Lm 3 b := by
    rw [Lm3_val, sub_pos, div_lt_iff₀ (by linarith)]; linarith
  have hT0 := Lm3_nonneg hb1
  set T := Lm 3 b with hT
  set R := Rw (Lm 4 c) (Lm 5 d)
  have hbT : b * (2 - T) = 2 - 3 * T := by
    rw [hT, Lm3_val]; have : (3 : ℝ) - b ≠ 0 := by intro h; linarith
    field_simp; ring
  have hp : pm 3 b = T / 2 := by unfold pm; rw [← hT]; push_cast; ring
  have hPh : PhT (1 - a) T = (2 - T) * (pm 3 b * (1 + b - a)) := by
    rw [hp]; unfold PhT; linear_combination (-T / 2) * hbT
  have hPh0 : 0 ≤ PhT (1 - a) T := by
    rw [hPh, hp]; apply mul_nonneg hT2.le (mul_nonneg (by linarith) (by linarith))
  have hc1 : Continuous fun ω => ∑ j ∈ range 43, KR a j * Mj T (R ω) j - a * eps2Q := by
    unfold Mj R Rw; fun_prop
  have hc2 : Continuous fun ω => -(2 - T) / 3 * ∑ p ∈ range 42, ((Dep.betaJ 42 p : ℚ) :
      ℝ) * Sp T (R ω) p
      - (2 - T) * gT 43 / 12 := by
    unfold Sp R Rw; fun_prop
  have e : ∀ ω, I5 a T (R ω) = PhT (1 - a) T / a * (∑ j ∈ range 43,
      KR a j * Mj T (R ω) j - a * eps2Q) +
      (2 - T) * (-(2 - T) / 3 * ∑ p ∈ range 42, ((Dep.betaJ 42 p : ℚ) : ℝ) * Sp T (R ω) p
        - (2 - T) * gT 43 / 12) - (2 - T) * bern D4Packing.CellBounds.pC (3 / 2 * T) := by
    intro ω; unfold I5; ring
  simp_rw [e]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
  · have hC : Cfun b = bern D4Packing.CellBounds.pC (3 / 2 * T) := rfl
    rw [hC]
    have k1 := mul_le_mul_of_nonneg_left h1 (div_nonneg hPh0 ha.le)
    have k2 := mul_le_mul_of_nonneg_left h2 hT2.le
    have k3 : PhT (1 - a) T / a * (Fabcd a b c d - Fabcd 0 b c d) =
        (2 - T) * (pm 3 b * (1 + b - a) *
            ((Fabcd a b c d - Fabcd 0 b c d) / a)) := by rw [hPh]; ring
    rw [k3] at k1
    simp only [sub_zero, one_smul]
    linarith
  · exact (hc1.const_mul _).intervalIntegrable _ _
  · exact (hc2.const_mul _).intervalIntegrable _ _
  · exact ((hc1.const_mul _).add (hc2.const_mul _)).intervalIntegrable _ _
  · exact intervalIntegrable_const

/-- **Lemma A.3**, first part: `T₄ ≤ 2T₃/(2+T₃)` and `T₅ ≤ T₃/(1+T₃)`. (Here with the denominators
cleared.) -/
theorem dom45 {b c d : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d ≤ 1) :
    Lm 4 c * (2 + Lm 3 b) ≤ 2 * Lm 3 b ∧ Lm 5 d * (2 * (1 + Lm 3 b)) ≤ 2 * Lm 3 b := by
  have hc1 : c ≤ 1 := hcd.trans hd
  have hb1 : b ≤ 1 := hbc.trans hc1
  have h4 : Lm 4 c = (1 - c) / (2 - c) := by
    unfold Lm; push_cast
    rw [div_eq_div_iff (by intro h; linarith) (by intro h; linarith)]; ring
  have h5 : Lm 5 d = 2 * (1 - d) / (5 - 3 * d) := by unfold Lm; congr 1; push_cast; ring
  have h3b : 0 < 3 - b := by linarith
  have e1 : 2 + Lm 3 b = 4 * (2 - b) / (3 - b) := by rw [Lm3_val]; field_simp; ring
  have e2 : 2 * (1 + Lm 3 b) = 2 * (5 - 3 * b) / (3 - b) := by rw [Lm3_val]; field_simp; ring
  constructor
  · rw [e1, h4, Lm3_val, div_mul_div_comm, mul_div_assoc', div_le_div_iff₀ (by nlinarith) h3b]
    nlinarith [mul_nonneg (sub_nonneg.mpr hbc) h3b.le]
  · rw [e2, h5, Lm3_val, div_mul_div_comm, mul_div_assoc', div_le_div_iff₀ (by nlinarith) h3b]
    nlinarith [mul_nonneg (sub_nonneg.mpr (hbc.trans hcd)) h3b.le]

/-- **(2.5)**: the statement `Ineq25` holds, given `VPos`. -/
theorem ineq25_of_VPos (hV : VPos) : Ineq25 := by
  intro a b c d hR ha hb
  have hI := I5_le hR ha hb
  obtain ⟨ha0, hab, hbc, hcd, hd1, ha1⟩ := hR
  have hb1 : b ≤ 1 := hbc.trans (hcd.trans hd1)
  have hT2 : 0 < 2 - Lm 3 b := by
    rw [Lm3_val, sub_pos, div_lt_iff₀ (by linarith)]; linarith
  have hT0 := Lm3_nonneg hb1
  have hTa := Lm3_le hab hb1
  have hTo := Tord_of hb.le hbc hcd hd1
  obtain ⟨hd4, hd5⟩ := dom45 hb.le hbc hcd hd1
  set T := Lm 3 b with hT
  set T4 := Lm 4 c
  set T5 := Lm 5 d
  obtain ⟨B, hBdef⟩ : ∃ B, B = 1 - a := ⟨_, rfl⟩
  have haB : a = 1 - B := by linarith
  have hB0 : 0 < B := by linarith
  have hB1 : B < 1 := by linarith
  have h2B : 0 < 2 + B := by linarith
  -- `T₃ = 2Bξ/(2+B)` with `0 ≤ ξ ≤ 1`
  set ξ := T * (2 + B) / (2 * B) with hxi
  have hx0 : 0 ≤ ξ := by rw [hxi]; positivity
  have hx1 : ξ ≤ 1 := by
    rw [hxi, div_le_one (by positivity)]
    rw [Lm3_val a, le_div_iff₀ (by linarith)] at hTa
    rw [haB] at hTa; linarith
  have hTx : T = 2 * B * ξ / (2 + B) := by rw [hxi]; field_simp
  have hD : 0 < 2 + B + B * ξ := by positivity
  have hD2 : 0 < 2 + B + 2 * B * ξ := by positivity
  have e2T : 2 + T = 2 * (2 + B + B * ξ) / (2 + B) := by rw [hTx]; field_simp
  -- `rT₃ = T₄(1−ω²) + T₅ω²`, and the bound on `r` of Lemma A.3
  obtain ⟨r, hrc, hrT, hr0, hr1⟩ : ∃ r : ℝ → ℝ, Continuous r ∧ (∀ ω, Rw T4 T5 ω = T * r ω) ∧
      (∀ ω, 0 ≤ ω → ω ≤ 1 → 0 ≤ r ω) ∧
      (∀ ω, 0 ≤ ω → ω ≤ 1 → r ω * (2 + T) / 2 ≤ 1 - T / (2 * (1 + T)) * ω ^ 2) := by
    rcases eq_or_lt_of_le hT0 with h0 | hpos
    · have h4 : T4 = 0 := le_antisymm (by rw [h0]; exact hTo.h43) (hTo.h5.trans hTo.h54)
      have h5 : T5 = 0 := le_antisymm (by rw [← h4]; exact hTo.h54) hTo.h5
      refine ⟨fun _ => 0, continuous_const, ?_, fun _ _ _ => le_rfl, ?_⟩
      · intro ω; unfold Rw; rw [h4, h5]; ring
      · intro ω _ _; rw [← h0]; norm_num
    · refine ⟨fun ω => Rw T4 T5 ω / T, by unfold Rw; fun_prop, ?_, ?_, ?_⟩
      · intro ω; field_simp
      · intro ω h0 h1
        apply div_nonneg _ hT0
        unfold Rw
        have : 0 ≤ 1 - ω ^ 2 := by nlinarith
        exact add_nonneg (mul_nonneg (hTo.h5.trans hTo.h54) this) (mul_nonneg hTo.h5 (sq_nonneg _))
      · intro ω h0 h1
        have hw : 0 ≤ 1 - ω ^ 2 := by nlinarith
        have hw2 := sq_nonneg ω
        have h1T : 0 < 2 * (1 + T) := by linarith
        have k4 : T4 ≤ 2 * T / (2 + T) := by rw [le_div_iff₀ (by linarith)]; exact hd4
        have k5 : T5 ≤ 2 * T / (2 * (1 + T)) := by rw [le_div_iff₀ h1T]; exact hd5
        have k : Rw T4 T5 ω ≤ 2 * T / (2 + T) * (1 - ω ^ 2) + 2 * T / (2 * (1 + T)) * ω ^ 2 := by
          unfold Rw
          exact add_le_add (mul_le_mul_of_nonneg_right k4 hw) (mul_le_mul_of_nonneg_right k5 hw2)
        have e : 1 - T / (2 * (1 + T)) * ω ^ 2 =
            (2 * T / (2 + T) * (1 - ω ^ 2) + 2 * T / (2 * (1 + T)) * ω ^
                2) * ((2 + T) / (2 * T)) := by
          field_simp; ring
        rw [e]
        calc Rw T4 T5 ω / T * (2 + T) / 2 = Rw T4 T5 ω * ((2 + T) / (2 * T)) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right k (by positivity)
  -- `η = r(2+T₃)/2`, with `0 ≤ η ≤ 1 − ϑω²`
  have hth : B * ξ / (2 + B + 2 * B * ξ) = T / (2 * (1 + T)) := by
    rw [hTx]; field_simp
  have hpos := hV ξ B hx0 hx1 hB0.le hB1.le (fun ω => r ω * (2 + T) / 2) (by fun_prop)
    (fun ω h0 h1 => ⟨by have := hr0 ω h0 h1; positivity, by rw [hth]; exact hr1 ω h0 h1⟩)
  have eV : ∀ ω, Vdep (r ω * (2 + T) / 2) ξ B = (2 + B + B * ξ) ^ 42 * Edep (Dep.termsB 42) (r
      ω) ξ B := by
    intro ω
    unfold Vdep
    congr 2
    rw [e2T]; field_simp
  simp_rw [eV] at hpos
  rw [intervalIntegral.integral_const_mul] at hpos
  have hE : 0 ≤ ∫ ω in (0 : ℝ)..1, Edep (Dep.termsB 42) (r ω) ξ B :=
    nonneg_of_mul_nonneg_right hpos (by positivity)
  have hcI : Continuous fun ω => I5 (1 - B) T (Rw T4 T5 ω) := by
    unfold I5 Mj Sp Rw; fun_prop
  have hle : ∫ ω in (0 : ℝ)..1, Edep (Dep.termsB 42) (r ω) ξ B ≤
      ∫ ω in (0 : ℝ)..1, (Dep.Sc : ℝ) * (2 + B) ^ 44 * I5 (1 - B) T (Rw T4 T5 ω) := by
    apply intervalIntegral.integral_mono_on zero_le_one
    · exact (Edep_cont ξ B hrc _).intervalIntegrable _ _
    · exact (hcI.const_mul _).intervalIntegrable _ _
    · intro ω hω
      have := Edep_le hB0 hB1 hx0 hx1 (hr0 ω hω.1 hω.2)
      rw [← hTx, ← hrT] at this
      exact this
  rw [intervalIntegral.integral_const_mul] at hle
  have hS : 0 < (Dep.Sc : ℝ) * (2 + B) ^ 44 := by rw [Sc_real]; positivity
  have hI0 : 0 ≤ ∫ ω in (0 : ℝ)..1, I5 (1 - B) T (Rw T4 T5 ω) :=
    nonneg_of_mul_nonneg_right (hE.trans hle) hS
  rw [← haB] at hI0
  have := nonneg_of_mul_nonneg_right (hI0.trans hI) hT2
  linarith

end D4Packing.Scalar
