/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.LemmaA4R
import D4Packing.Flags.Scalar.LemmaA1Bounds
import D4Packing.Flags.Scalar.Tail
import D4Packing.Flags.Scalar.Ineq27FromF0001

/-!
# Lemma A.4 for the quotient `𝒥`

The bound `𝒥 ≥ ∫₀¹ 𝒥' dω` for `𝒥 = (F(0,b,c,d) − F(0,0,c,d))/b`, where
`𝒥' = −((2−T₃)/3) Σ_{p<ν} β_p T₃ᵖ S_p(r) − (2−T₃) g(ν+1)/12` and
`β_p = Σ_{p<j≤ν} q_j⁺ (2/3)^(j−1−p)/(j+1)`, with the certificate package's bounds `q_j⁺`. As
`(2−T₃) g(ν+1)/12 ≤ g(ν+1)/6 ≤ ε₁`, this is at least `∫₀¹ 𝒥_* dω`. The proof follows that of
Lemma A.4: the difference of the conditional moments at `T₃` and at `2/3`, the factor
`T₃ − 2/3 = −b(2−T₃)/3`, equal powers of `T₃` collected, `q_j ≤ q_j⁺` for `j ≤ ν`, and the tail
bounded with `q_j ≤ (j+1)/6`.
-/

namespace D4Packing.Scalar

open D4Packing.CellBounds MeasureTheory intervalIntegral Finset Real D4Packing.PackingBounds

/-- `S'_p(T, R) = Σ_{k≤p} T^(p−k) Rᵏ`, which is `T₃ᵖ S_p(r)` at `T = T₃`, `R = rT₃`. -/
noncomputable def Sp (T R : ℝ) (p : ℕ) : ℝ := ∑ k ∈ range (p + 1), T ^ (p - k) * R ^ k

theorem Sp_succ (T R : ℝ) (p : ℕ) : Sp T R (p + 1) = T * Sp T R p + R ^ (p + 1) := by
  unfold Sp
  rw [sum_range_succ, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro k hk
    simp only [mem_range] at hk
    rw [show p + 1 - k = (p - k) + 1 by omega, pow_succ]
    ring
  · simp

theorem Sp_diff (T U R : ℝ) : ∀ n : ℕ,
    Sp T R n - Sp U R n = (T - U) * ∑ p ∈ range n, U ^ (n - 1 - p) * Sp T R p
  | 0 => by simp [Sp]
  | n + 1 => by
    rw [Sp_succ, Sp_succ, sum_range_succ]
    have ih := Sp_diff T U R n
    have e : ∑ p ∈ range n, U ^ (n + 1 - 1 - p) * Sp T R p =
        U * ∑ p ∈ range n, U ^ (n - 1 - p) * Sp T R p := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      simp only [mem_range] at hp
      rw [show n + 1 - 1 - p = (n - 1 - p) + 1 by omega, pow_succ]
      ring
    rw [e, show n + 1 - 1 - n = 0 by omega, pow_zero, one_mul]
    have : T * Sp T R n + R ^ (n + 1) - (U * Sp U R n + R ^ (n + 1)) =
        (T - U) * Sp T R n + U * (Sp T R n - Sp U R n) := by ring
    rw [this, ih]
    ring

/-- The regrouping in the proof of Lemma A.4:
`Σ_{n≤N} qₙ (S'_n(T) − S'_n(U))/(n+1) = (T − U) Σ_{p<N} β_p S'_p(T)`, collecting equal powers. -/
theorem regroup (N : ℕ) (q : ℕ → ℝ) (T U R : ℝ) :
    ∑ n ∈ range (N + 1), q n * (Sp T R n - Sp U R n) / (n + 1) =
      (T - U) * ∑ p ∈ range N,
        (∑ n ∈ range (N + 1), if p < n then q n * U ^ (n - 1 - p) / (n + 1) else 0) * Sp T R p := by
  simp_rw [Sp_diff T U R]
  have h1 : ∀ n ∈ range (N + 1), q n * ((T - U) * ∑ p ∈ range n,
      U ^ (n - 1 - p) * Sp T R p) / (n + 1) =
      (T - U) * ∑ p ∈ range N, (if p < n then q n * U ^ (n - 1 - p) / (n + 1) else
          0) * Sp T R p := by
    intro n hn
    simp only [mem_range] at hn
    have hf : (range N).filter (fun p => p < n) = range n := by
      ext p; simp only [mem_filter, mem_range]; omega
    have e2 : ∑ p ∈ range N, (if p < n then q n * U ^ (n - 1 - p) / (n + 1) else 0) * Sp T R p =
        ∑ p ∈ range n, q n * U ^ (n - 1 - p) / (n + 1) * Sp T R p := by
      rw [← hf, sum_filter]
      apply sum_congr rfl
      intro p _
      split_ifs <;> simp
    rw [e2]
    simp only [mul_sum, sum_div]
    apply sum_congr rfl
    intro p _
    ring
  rw [sum_congr rfl h1, ← mul_sum, sum_comm]
  congr 1
  apply sum_congr rfl
  intro p _
  rw [sum_mul]

theorem lsum_range {M : Type} [AddCommMonoid M] (f : ℕ → M) : ∀ n : ℕ,
    ((List.range n).map f).sum = ∑ i ∈ range n, f i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, lsum_range f n, sum_range_succ]
    simp

/-- The certificate package's bound `qₙ⁺` of Lemma A.1, as a real number. -/
noncomputable def qD (n : ℕ) : ℝ := (Dep.qplus 42 n : ℝ)

/-- **Lemma A.1**, the bound `q_j ≤ q_j⁺` for `j ≤ ν`, for the certificate package's `q_j⁺`. -/
theorem qR_le_qD (n : ℕ) (hn : n ≤ 42) : qR n ≤ qD n := by
  have h := qHi_le_qplus_chk
  rw [List.all_eq_true] at h
  have := h n (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq] at this
  unfold qD
  exact (le_qHi n).trans (by exact_mod_cast this)

/-- The certificate package's `β_p` is `Σ_{p<n≤42} qₙ⁺ (2/3)^(n−1−p)/(n+1)`, the inner sum of `𝒥_*`.
-/
theorem betaJ_cast (p : ℕ) (hp : p < 42) :
    ((Dep.betaJ 42 p : ℚ) : ℝ) =
      ∑ n ∈ range (42 + 1), if p < n then qD n * (2 / 3 : ℝ) ^ (n - 1 - p) / (n + 1) else 0 := by
  unfold Dep.betaJ
  rw [lsum_range]
  push_cast
  rw [show (43 : ℕ) = (p + 1) + (42 - p) by omega, sum_range_add]
  have h0 : ∑ x ∈ range (p + 1), (if p < x then qD x * (2 / 3 : ℝ) ^ (x - 1 - p) / (x + 1) else
      0) = 0 := by
    apply sum_eq_zero
    intro x hx
    simp only [mem_range] at hx
    rw [ite_eq_right (by omega)]
  rw [h0, zero_add]
  apply sum_congr rfl
  intro x _
  rw [ite_eq_left (by omega)]
  unfold qD Dep.T23
  push_cast
  ring

theorem tri_poly (q : ℕ → ℝ) (M : ℕ) (T3 T4 T5 : ℝ) :
    Etri (fun u v => ∑ n ∈ range M, q n * zf T3 T4 T5 u v ^ n) =
      ∫ ω in (0 : ℝ)..1, ∑ n ∈ range M, q n * Mj T3 (Rw T4 T5 ω) n := by
  rw [tri_moment (fun z => ∑ n ∈ range M, q n * z ^ n) (by fun_prop)]
  apply intervalIntegral.integral_congr
  intro ω _
  simp only
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_const_mul, int_lin_pow]
    unfold Mj
    ring
  · intro j _; apply Continuous.intervalIntegrable; fun_prop

theorem Mj_eq (T R : ℝ) (n : ℕ) : Mj T R n = Sp T R n / (n + 1) := rfl

/-- **Lemma A.4** for `𝒥`: `𝒥 ≥ ∫₀¹ 𝒥_* dω`. (Here with the smaller `(2−T₃) g(43)/12` in place
of `ε₁`, and the certificate package's `β_p` for the inner sums.) -/
theorem J_ge {b c d : ℝ} (hb : 0 < b) (hbc : b ≤ c) (hcd : c ≤ d) (hd1 : d ≤ 1) :
    ∫ ω in (0 : ℝ)..1, (-(2 - Lm 3 b) / 3 * ∑ p ∈ range 42, ((Dep.betaJ 42 p : ℚ) : ℝ) *
        Sp (Lm 3 b) (Rw (Lm 4 c) (Lm 5 d) ω) p - (2 - Lm 3 b) * gT 43 / 12)
      ≤ (Fabcd 0 b c d - Fabcd 0 0 c d) / b := by
  have hc0 : 0 ≤ c := hb.le.trans hbc
  have hb1 : b ≤ 1 := hbc.trans (hcd.trans hd1)
  rw [Fabcd_zero hb.le hbc hcd hd1, Fabcd_zero le_rfl hc0 hcd hd1, L3_zero]
  set T3 := Lm 3 b with hT3
  set T4 := Lm 4 c; set T5 := Lm 5 d
  have hTo : Tord T3 T4 T5 := Tord_of hb.le hbc hcd hd1
  have hTo0 : Tord (2 / 3) T4 T5 := by have := Tord_of le_rfl hc0 hcd hd1; rwa [L3_zero] at this
  have hT3v : T3 = 2 * (1 - b) / (3 - b) := Lm3_val b
  have h3b : 0 < 3 - b := by linarith
  have hT23 : T3 ≤ 2 / 3 := by rw [hT3v, div_le_iff₀ h3b]; linarith
  have hg := gT_nonneg 43
  set G : ℝ → ℝ := fun z => ∑ n ∈ range 43, qD n * z ^ n with hG
  -- at a fixed point `(u, v)`, by the truncation of the series of `Φ`
  have hpt : ∀ u v, InTri u v →
      G (zf T3 T4 T5 u v) - G (zf (2 / 3) T4 T5 u v) - (2 / 3 - T3) * gT 43 / 4 ≤
        PhiZ T3 T4 T5 u v - PhiZ (2 / 3) T4 T5 u v := by
    intro u v h
    have r1 := zf_range hTo h
    have r0 := zf_range hTo0 h
    obtain ⟨hv, hvu, hu⟩ := h
    have hu2 : 0 ≤ 1 - u ^ 2 := by nlinarith
    have hu2' : 1 - u ^ 2 ≤ 1 := by nlinarith
    have hdz : zf (2 / 3) T4 T5 u v - zf T3 T4 T5 u v = (2 / 3 - T3) * (1 - u ^
        2) := by unfold zf; ring
    have hle : zf T3 T4 T5 u v ≤ zf (2 / 3) T4 T5 u v := by nlinarith
    have hdiff : zf (2 / 3) T4 T5 u v - zf T3 T4 T5 u v ≤ 2 / 3 - T3 := by
      rw [hdz]; nlinarith
    unfold PhiZ
    rw [clamp_of r1.1 r1.2, clamp_of r0.1 r0.2]
    have := Phi_diff_ge2 r1.1 hle r0.2 42 qD (fun n hn => qR_le_qD n hn)
    have e : G (zf T3 T4 T5 u v) - G (zf (2 / 3) T4 T5 u v) =
        ∑ n ∈ range (42 + 1), qD n * (zf T3 T4 T5 u v ^ n - zf (2 / 3) T4 T5 u v ^ n) := by
      simp only [hG, ← sum_sub_distrib]
      apply sum_congr rfl; intro n _; ring
    rw [e]
    nlinarith
  have hzc : ∀ T : ℝ, Continuous (Function.uncurry fun u v => G (zf T T4 T5 u v)) := by
    intro T; simp only [hG]; unfold zf; fun_prop
  have hcP : ∀ T, Continuous (Function.uncurry (PhiZ T T4 T5)) := fun T => PhiZ_cont _ _ _
  have hc1 : Continuous (Function.uncurry fun u v =>
      G (zf T3 T4 T5 u v) - G (zf (2 / 3) T4 T5 u v)) := by
    have := (hzc T3).sub (hzc (2 / 3)); exact this
  have hc2 : Continuous (Function.uncurry fun u v =>
      G (zf T3 T4 T5 u v) - G (zf (2 / 3) T4 T5 u v) - (2 / 3 - T3) * gT 43 / 4) := by
    have := hc1.sub (continuous_const (y := (2 / 3 - T3) * gT 43 / 4)); exact this
  have hc3 : Continuous (Function.uncurry fun u v =>
      PhiZ T3 T4 T5 u v - PhiZ (2 / 3) T4 T5 u v) := by
    have := (hcP T3).sub (hcP (2 / 3)); exact this
  have hmono := Etri_mono hc2 hc3 hpt
  rw [Etri_sub (hcP T3) (hcP (2 / 3)), Etri_sub hc1 continuous_const, Etri_const,
    Etri_sub (hzc T3) (hzc (2 / 3))] at hmono
  rw [hG, tri_poly, tri_poly, ← intervalIntegral.integral_sub] at hmono
  · -- collect equal powers of `T₃` and divide by `b`
    rw [le_div_iff₀ hb]
    have hT : T3 - 2 / 3 = -(b * (2 - T3) / 3) := by rw [hT3v]; field_simp; ring
    have hint : ∫ ω in (0 : ℝ)..1, (-(2 - T3) / 3 * ∑ p ∈ range 42, ((Dep.betaJ 42 p : ℚ) : ℝ) *
        Sp T3 (Rw T4 T5 ω) p - (2 - T3) * gT 43 / 12) =
        (∫ ω in (0 : ℝ)..1, (∑ n ∈ range 43, qD n * Mj T3 (Rw T4 T5 ω) n -
          ∑ n ∈ range 43, qD n * Mj (2 / 3) (Rw T4 T5 ω) n)) / b - (2 - T3) * gT 43 / 12 := by
      rw [intervalIntegral.integral_sub, intervalIntegral.integral_const,
          ← intervalIntegral.integral_div]
      · simp only [sub_zero, one_smul]
        congr 1
        apply intervalIntegral.integral_congr
        intro ω _
        simp only
        rw [← sum_sub_distrib]
        have e3 : ∀ n ∈ range 43, qD n * Mj T3 (Rw T4 T5 ω) n - qD n * Mj (2 / 3) (Rw T4 T5 ω) n =
            qD n * (Sp T3 (Rw T4 T5 ω) n - Sp (2 / 3) (Rw T4 T5 ω) n) / (n + 1) := by
          intro n _; rw [Mj_eq, Mj_eq]; ring
        rw [sum_congr rfl e3, show (43 : ℕ) = 42 + 1 from rfl, regroup, hT]
        have e4 : ∀ p ∈ range 42, ((Dep.betaJ 42 p : ℚ) : ℝ) =
            ∑ n ∈ range (42 + 1), if p < n then qD n * (2 / 3 : ℝ) ^ (n - 1 - p) / (n + 1) else 0 :=
          fun p hp => betaJ_cast p (mem_range.mp hp)
        rw [sum_congr rfl (fun p hp => by rw [e4 p hp])]
        field_simp
      · apply Continuous.intervalIntegrable; unfold Sp Rw; fun_prop
      · exact intervalIntegrable_const
    rw [hint]
    have hmono' := hmono
    have : (2 - T3) * gT 43 / 12 * b = (2 / 3 - T3) * gT 43 / 4 := by rw [hT3v]; field_simp; ring
    rw [sub_mul, div_mul_cancel₀ _ hb.ne', this]
    linarith
  · apply Continuous.intervalIntegrable; unfold Mj Rw; fun_prop
  · apply Continuous.intervalIntegrable; unfold Mj Rw; fun_prop

end D4Packing.Scalar
