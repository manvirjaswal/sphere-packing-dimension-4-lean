/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq25PolyETerms

/-!
# The polynomial `E` against the exact integrand

For `0 < B < 1`, `0 ≤ ξ ≤ 1`, `r ≥ 0` and `T₃ = 2Bξ/(2+B)`, the certificate package's polynomial
`E(r, ξ, B)` is at most `10²² (2+B)⁴⁴` times the exact second integrand of Appendix A.3: the
roundings of Appendix A.5 keep a lower bound.
-/

namespace D4Packing.Scalar

open D4Packing.CellBounds Real Finset Dep D4Packing.PackingBounds

/-- `(2 − T₃) p₃(b) (1 + b − a) = (1+B)T₃ − ½(3+B)T₃²`, in the variables `B = 1 − a`, `T = T₃`. -/
noncomputable def PhT (B T : ℝ) : ℝ := (1 + B) * T - (3 + B) * T ^ 2 / 2

/-- The second integrand of Appendix A.3, `(2−T₃) p₃(b)(1+b−a) 𝓡_* + (2−T₃)(𝒥' − C(b))`, in `a`,
`T = T₃` and `R = rT₃`, with the bound `𝒥'` of `𝒥` in place of `𝒥_*`. -/
noncomputable def I5 (a T R : ℝ) : ℝ :=
  PhT (1 - a) T * ((∑ j ∈ range 43, KR a j * Mj T R j - a * eps2Q) / a)
    + (2 - T) * (-(2 - T) / 3 * ∑ p ∈ range 42,
        ((Dep.betaJ 42 p : ℚ) : ℝ) * Sp T R p - (2 - T) * gT 43 / 12
        - bern pC (3 / 2 * T))

theorem Sp_mul (T r : ℝ) (p : ℕ) : Sp T (T * r) p = T ^ p * Sr p r := by
  unfold Sp Sr
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  simp only [mem_range] at hk
  rw [mul_pow, ← mul_assoc, ← pow_add, show p - k + k = p by omega]

theorem Sr_nonneg (p : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ Sr p r := sum_nonneg fun k _ => pow_nonneg hr k

theorem Sr_zero (r : ℝ) : Sr 0 r = 1 := by simp [Sr]

theorem KR_Rc {B : ℝ} (hB0 : 0 < B) (hB1 : B < 1) (j :
    ℕ) : KR (1 - B) j / (1 - B) * B ^ j = Rc j B := by
  have h1 : (1 : ℝ) - B ≠ 0 := by intro h; linarith
  have h2 : B ^ j ≠ 0 := pow_ne_zero _ hB0.ne'
  unfold KR Rc
  rw [sub_sub_cancel]
  have e : ∑ i ∈ range (43 - j), (alphaQ i j : ℝ) * ((1 - B ^ i) * B ^ j / (1 - B)) =
      (∑ i ∈ range (43 - j), (alphaQ i j : ℝ) * (1 - B ^ i)) * (B ^ j / (1 - B)) := by
    rw [sum_mul]; apply sum_congr rfl; intro i _; ring
  rw [e]
  generalize (∑ i ∈ range (43 - j), (alphaQ i j : ℝ) * (1 - B ^ i)) = S
  field_simp
  ring

theorem pC_eq : Dep.C45 = D4Packing.CellBounds.pC := rfl

theorem Cp_len : Cp.length = 9 := by decide +kernel

theorem Sc_div : Dep.Sc / (Dep.Dm * 2 ^ (Dep.C45.length - 1)) = 78125000000000 := by decide +kernel

theorem ev_Cp (T : ℝ) : evZ Cp T = (Dep.Sc : ℝ) * ((2 - T) * bern D4Packing.CellBounds.pC
    (3 / 2 * T)) := by
  unfold Cp
  rw [Sc_div, evZ_pmul, evZ_psmul, evZ_series, Sc_real, pC_eq]
  unfold bern
  have hl : D4Packing.CellBounds.pC.length = 8 := rfl
  rw [hl]
  have hx : evZ (psmul 3 pX) T = 3 * T := by rw [evZ_psmul]; simp [pX]
  have hy : evZ (Dep.pC 2) T = 2 := by simp [Dep.pC]
  have hz : evZ [2, -1] T = 2 - T := by simp; ring
  rw [hx, hy, hz]
  have : ∀ i ∈ range 8, (coef D4Packing.CellBounds.pC
      i : ℝ) * ((8 - 1).choose i : ℝ) * (3 * T) ^ i * (2 - 3 * T) ^ (8 - 1 - i) =
      2 ^ 7 * (((8 - 1).choose i : ℝ) * (D4Packing.CellBounds.pC.getD i 0 : ℝ) * (3 / 2 * T) ^ i *
          (1 - 3 / 2 * T) ^ (8 - 1 - i)) := by
    intro i hi
    simp only [mem_range] at hi
    have e1 : (3 * T) ^ i = 2 ^ i * (3 / 2 * T) ^ i := by rw [← mul_pow]; ring
    have e2 : (2 - 3 * T) ^ (8 - 1 - i) = 2 ^ (8 - 1 - i) * (1 - 3 / 2 * T) ^ (8 - 1 - i) := by
      rw [← mul_pow]; ring
    have e3 : (2 : ℝ) ^ 7 = 2 ^ i * 2 ^ (8 - 1 - i) := by rw [← pow_add]; congr 1; omega
    rw [e1, e2, e3]; unfold coef; ring
  rw [sum_congr rfl this, ← mul_sum]
  push_cast
  ring

/-- `g(43)/6 ≤ ε₁`, so that the tail term of `𝒥'` is at most `ε₁`. -/
theorem eps1_ge : gT 43 / 6 ≤ ((Dep.eps1 42 : ℚ) : ℝ) := by
  have : (Dep.eps1 42 : ℚ) = 43 * 44 / 6 * (2 / 3) ^ 43 / (1 - 2 / 3 * 45 / 43) := by
    unfold Dep.eps1 Dep.T23; norm_num
  rw [this]
  unfold gT
  push_cast
  have h : (0 : ℝ) < (2 / 3) ^ 43 := by positivity
  nlinarith

theorem split4 (W P R t a b c : ℝ) : W * (P * R + t * (a - b - c)) =
    W * (P * R) + W * (t * a) + -(W * (t * b)) + -(W * (t * c)) := by ring

/-- For `0 < B < 1`, `0 ≤ ξ ≤ 1`, `r ≥ 0` and `T₃ = 2Bξ/(2+B)`, `E(r, ξ, B)` is at most
`10²² (2+B)⁴⁴` times the second integrand of Appendix A.3: the roundings of Appendix A.5 keep a
lower bound. -/
theorem Edep_le {B ξ r : ℝ} (hB0 : 0 < B) (hB1 : B < 1) (hx0 : 0 ≤ ξ) (hx1 : ξ ≤ 1) (hr : 0 ≤ r) :
    Edep (Dep.termsB 42) r ξ B ≤
      (Dep.Sc : ℝ) * (2 + B) ^ 44 * I5 (1 - B) (2 * B * ξ / (2 + B)) (2 * B * ξ / (2 + B) * r) := by
  have hS : (0 : ℝ) ≤ (Dep.Sc : ℝ) := by rw [Sc_real]; positivity
  have h2B : 0 < 2 + B := by linarith
  set T := 2 * B * ξ / (2 + B) with hT
  have hTB : 2 * B * ξ = T * (2 + B) := by rw [hT]; field_simp
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have hT2 : T ≤ 2 := by
    rw [hT, div_le_iff₀ h2B]; nlinarith [mul_le_of_le_one_right (by linarith : (0:ℝ) ≤ 2 * B) hx1]
  rw [Edep_termsB]
  unfold I5
  rw [sub_sub_cancel, split4]
  have hPh : 2 * B * ξ * ((1 + B) * (2 + B) - (3 + B) * B * ξ) = (2 + B) ^ 2 * PhT B T := by
    unfold PhT
    have : (3 + B) * B * ξ = (3 + B) * (T * (2 + B)) / 2 := by rw [← hTB]; ring
    rw [this, hTB]; ring
  have hPh0 : 0 ≤ 2 * B * ξ * ((1 + B) * (2 + B) - (3 + B) * B * ξ) := by
    apply mul_nonneg (by positivity)
    have : (3 + B) * B * ξ ≤ (3 + B) * B := mul_le_of_le_one_right (by positivity) hx1
    nlinarith
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · -- the terms from `𝓡_*`
    have e : (∑ j ∈ range 43, KR (1 - B) j * Mj T (T * r) j - (1 - B) * eps2Q) / (1 - B) =
        ∑ j ∈ range 43, (Rc j B - if j = 0 then (eps2Q : ℝ) else
            0) / (j + 1) * (2 * ξ / (2 + B)) ^ j * Sr j r := by
      have h1 : (1 : ℝ) - B ≠ 0 := by intro h; linarith
      have e1 : ∀ j ∈ range 43, (Rc j B - if j = 0 then (eps2Q : ℝ) else
          0) / (j + 1) * (2 * ξ / (2 + B)) ^ j * Sr j r
          = KR (1 - B) j * Mj T (T * r) j / (1 - B) - if j = 0 then (eps2Q : ℝ) else 0 := by
        intro j _
        rw [Mj_eq, Sp_mul, ← KR_Rc hB0 hB1 j]
        have hTj : T ^ j = B ^ j * (2 * ξ / (2 + B)) ^ j := by rw [← mul_pow, hT]; ring
        split_ifs with h0
        · subst h0; simp [Sr_zero]
        · rw [hTj]; ring
      rw [sum_congr rfl e1, sum_sub_distrib, ← sum_div,
          sum_ite_eq' (range 43) 0 (fun _ => (eps2Q : ℝ)),
        ite_eq_left (by simp)]
      field_simp
    rw [e, mul_sum, mul_sum]
    apply sum_le_sum
    intro j hj
    simp only [mem_range] at hj
    have h := evRj_le j (by omega) hB0.le hB1
    have hw : 0 ≤ 2 ^ j * ξ ^ j * (2 + B) ^ (42 - j) * Sr j r * (2 * B * ξ *
        ((1 + B) * (2 + B) - (3 + B) * B * ξ)) :=
      mul_nonneg (mul_nonneg (by positivity) (Sr_nonneg j hr)) hPh0
    have h' := mul_le_mul_of_nonneg_right h hw
    have e44 : (2 + B) ^ 44 * (2 * ξ / (2 + B)) ^ j = 2 ^ j * ξ ^ j * (2 + B) ^ (42 - j) * (2 +
        B) ^ 2 := by
      rw [div_pow, mul_pow, mul_div_assoc', div_eq_iff (by positivity)]
      have : (2 + B) ^ 44 = (2 + B) ^ (42 - j) * (2 + B) ^ 2 * (2 + B) ^ j := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [this]; ring
    calc _ = evZ (Dep.Rj 42 j) B * (2 ^ j * ξ ^ j * (2 + B) ^ (42 - j) * Sr j r *
          (2 * B * ξ * ((1 + B) * (2 + B) - (3 + B) * B * ξ))) := by ring
      _ ≤ _ := h'
      _ = (Dep.Sc : ℝ) * (PhT B T *
          ((Rc j B - if j = 0 then (eps2Q : ℝ) else 0) / (j + 1) * Sr j r)) *
          (2 ^ j * ξ ^ j * (2 + B) ^ (42 - j) * (2 + B) ^ 2) := by rw [hPh]; ring
      _ = _ := by rw [← e44]; ring
  · -- the terms from `𝒥_*`
    rw [mul_sum, mul_sum, mul_sum]
    apply sum_le_sum
    intro j hj
    simp only [mem_range] at hj
    rw [Sp_mul, hTB]
    have h := le_upperZ (Dep.betaJ 42 j / 3)
    push_cast at h
    have hw : 0 ≤ (T * (2 + B)) ^ j * (2 + B) ^ (42 - j) * Sr j r * (2 * (2 + B) - T *
        (2 + B)) ^ 2 :=
      mul_nonneg (mul_nonneg (by positivity) (Sr_nonneg j hr)) (sq_nonneg _)
    have h' := mul_le_mul_of_nonneg_right h hw
    have e44 : (2 + B) ^ 44 = (2 + B) ^ j * (2 + B) ^ (42 - j) * (2 + B) ^ 2 := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [e44]
    rw [mul_pow] at h' ⊢
    linarith
  · -- the terms with `ε₁`
    rw [Sr_zero]
    have h1 := le_upperZ (2 * Dep.eps1 42)
    have h2 := le_upperZ (-Dep.eps1 42)
    push_cast at h1 h2
    have h3 := eps1_ge
    have hg := gT_nonneg 43
    set e := ((Dep.eps1 42 : ℚ) : ℝ)
    set P := (2 + B) ^ 43 with hP
    have hP0 : 0 < P := by positivity
    have e44 : (2 + B) ^ 44 = P * (2 + B) := by rw [hP, ← pow_succ]
    have eT : 2 * B * P * ξ = T * (P * (2 + B)) := by linear_combination P * hTB
    rw [mul_assoc (-(Dep.upperZ (-Dep.eps1 42) : ℝ)), eT]
    have hQ : 0 < P * (2 + B) := by positivity
    have k1 := mul_le_mul_of_nonneg_right h1 hQ.le
    have k2 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hT0 hQ.le)
    have k3 : (2 - T) * ((2 - T) * gT 43 / 12) ≤ (2 - T) * e := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      nlinarith
    have k4 := mul_le_mul_of_nonneg_left k3 (mul_nonneg hS hQ.le)
    linarith
  · -- the terms with `C(b)`
    have h : ∑ k ∈ range Cp.length, -(coef Cp k : ℝ) * ((2 * B) ^ k * (2 + B) ^
        (42 + 2 - k)) * ξ ^ k * Sr 0 r =
        -((2 + B) ^ 44 * evZ Cp T) := by
      rw [evZ_eq_sum, mul_sum, ← sum_neg_distrib]
      apply sum_congr rfl
      intro k hk
      rw [Cp_len] at hk
      simp only [mem_range] at hk
      have e44 : (2 + B) ^ 44 = (2 + B) ^ (42 + 2 - k) * (2 +
          B) ^ k := by rw [← pow_add]; congr 1; omega
      have : (2 * B) ^ k * ξ ^ k = T ^ k * (2 + B) ^ k := by rw [← mul_pow, hTB, mul_pow]
      rw [Sr_zero, e44]
      linear_combination (-(coef Cp k : ℝ) * (2 + B) ^ (42 + 2 - k)) * this
    rw [h, ev_Cp]
    apply le_of_eq; ring

end D4Packing.Scalar
