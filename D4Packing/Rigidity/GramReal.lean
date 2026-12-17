/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs

/-!
# The real inequality of the proof of Lemma D.4

The inequality on the eigenvalues `m_i` of `M = Ûᵗ W` and the diagonal entries `S_ii` of `S` that
ends the proof of Lemma D.4 (Section D.7).
-/

open Finset

namespace D4Packing.Rigidity

/-- The last step of the proof of Lemma D.4, with `s_i = S_ii`: if `Σ a_i = r` for
`a_i = 6 − m_i²/6` and `Γ ≥ Σ_i [12 S_ii + (a_i − S_ii)²]`, then `t = 48 − 2 Σ m_i` is at most
`6 − √(36 − Γ)`. -/
lemma gram_real (m s : Fin 4 → ℝ) (hm : ∀ i, 0 ≤ m i) (hs : ∀ i, 0 ≤ s i)
    (hsum : ∑ i, (6 - m i ^ 2 / 6) = ∑ i, s i) (Γ : ℝ)
    (hG : ∑ i, ((6 - m i ^ 2 / 6 - s i) ^ 2 + 12 * s i) ≤ Γ) (h36 : Γ ≤ 36) :
    48 - 2 * ∑ i, m i ≤ 6 - Real.sqrt (36 - Γ) := by
  set a : Fin 4 → ℝ := fun i => 6 - m i ^ 2 / 6 with ha
  set r : ℝ := ∑ i, s i with hr
  set E2 : ℝ := ∑ i, (a i - s i) ^ 2 with hE2
  have hE20 : 0 ≤ E2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  set E : ℝ := Real.sqrt E2 with hE
  have hEsq : E ^ 2 = E2 := Real.sq_sqrt hE20
  have hE0 : 0 ≤ E := Real.sqrt_nonneg _
  have hr0 : 0 ≤ r := Finset.sum_nonneg fun i _ => hs i
  have h12 : 12 * r + E2 ≤ Γ := by
    have : ∑ i, ((a i - s i) ^ 2 + 12 * s i) = E2 + 12 * r := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 : ∑ i, ((a i - s i) ^ 2 + 12 * s i) ≤ Γ := hG
    linarith
  have hE6 : E ≤ 6 := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith
  set A : ℝ := r + E with hA
  have hA6 : A ≤ 6 := by nlinarith [sq_nonneg (E - 6)]
  have hA0 : 0 ≤ A := by linarith
  set mA : ℝ := Real.sqrt (36 - 6 * A) with hmA
  have hmA0 : 0 ≤ mA := Real.sqrt_nonneg _
  have hmAsq : mA ^ 2 = 36 - 6 * A := Real.sq_sqrt (by linarith)
  -- each a_i ≤ r + E = A
  have hai : ∀ i, a i ≤ A := by
    intro i
    have h1 : s i ≤ r := Finset.single_le_sum (fun j _ => hs j) (Finset.mem_univ i)
    have h2 : (a i - s i) ^ 2 ≤ E2 :=
      Finset.single_le_sum (f := fun j => (a j - s j) ^ 2) (fun j _ =>
          sq_nonneg _) (Finset.mem_univ i)
    have h3 : a i - s i ≤ E := by
      by_contra hcon
      rw [not_le] at hcon
      nlinarith
    linarith
  -- m_A = √(36 − 6A) ≤ m_i, as a_i ≤ A
  have hmi : ∀ i, mA ≤ m i := by
    intro i
    have h1 : mA ^ 2 ≤ m i ^ 2 := by
      have := hai i
      simp only [ha] at this
      nlinarith
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [hm i]
  -- Σ a_i² ≤ A²
  have hs2 : ∑ i, s i ^ 2 ≤ r ^ 2 := by
    rw [sq r, hr, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => hs j) (Finset.mem_univ i)) (hs i)
  have hsb : ∑ i, s i * (a i - s i) ≤ r * E := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ s (fun i => a i - s i)
    have h1 : (∑ i, s i * (a i - s i)) ^ 2 ≤ (r * E) ^ 2 := by
      calc (∑ i, s i * (a i - s i)) ^ 2 ≤ (∑ i, s i ^ 2) * E2 := hcs
        _ ≤ r ^ 2 * E2 := mul_le_mul_of_nonneg_right hs2 hE20
        _ = (r * E) ^ 2 := by rw [mul_pow, hEsq]
    by_contra hcon
    rw [not_le] at hcon
    have : 0 ≤ r * E := mul_nonneg hr0 hE0
    nlinarith
  have ha2 : ∑ i, a i ^ 2 ≤ A ^ 2 := by
    have h1 : ∑ i, a i ^ 2 = ∑ i, s i ^ 2 + 2 * ∑ i, s i * (a i - s i) + E2 := by
      rw [hE2, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    nlinarith
  -- Σ (6 − m_i)² ≤ (6 − m_A)², as the factor 6/(6 + m)² increases in a
  have hx2 : ∑ i, (6 - m i) ^ 2 ≤ (6 - mA) ^ 2 := by
    have h1 : ∀ i, (6 - m i) ^ 2 * (6 + mA) ^ 2 ≤ 36 * a i ^ 2 := by
      intro i
      have e1 : 36 * a i ^ 2 = (6 - m i) ^ 2 * (6 + m i) ^ 2 := by simp only [ha]; ring
      rw [e1]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have := hmi i
      nlinarith [hm i]
    have h2 : (∑ i, (6 - m i) ^ 2) * (6 + mA) ^ 2 ≤ 36 * A ^ 2 := by
      rw [Finset.sum_mul]
      calc ∑ i, (6 - m i) ^ 2 * (6 + mA) ^ 2 ≤ ∑ i, 36 * a i ^ 2 :=
            Finset.sum_le_sum fun i _ => h1 i
        _ = 36 * ∑ i, a i ^ 2 := by rw [Finset.mul_sum]
        _ ≤ 36 * A ^ 2 := by linarith
    have h3 : 36 * A ^ 2 = (6 - mA) ^ 2 * (6 + mA) ^ 2 := by
      have : 6 * A = (6 - mA) * (6 + mA) := by nlinarith
      calc 36 * A ^ 2 = (6 * A) ^ 2 := by ring
        _ = ((6 - mA) * (6 + mA)) ^ 2 := by rw [this]
        _ = _ := by ring
    rw [h3] at h2
    have hpos : 0 < (6 + mA) ^ 2 := by positivity
    exact le_of_mul_le_mul_right h2 hpos
  -- t = r + 6 Σ a_i²/(6 + m_i)² = r + Σ (6 − m_i)²/6
  have ht : 48 - 2 * ∑ i, m i = r + (∑ i, (6 - m i) ^ 2) / 6 := by
    have h1 : ∑ i, (2 * (6 - m i)) = ∑ i, (a i + (6 - m i) ^ 2 / 6) :=
      Finset.sum_congr rfl fun i _ => by simp only [ha]; ring
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div] at h1
    have h2 : ∑ i, a i = r := hsum
    have h3 : ∑ _i : Fin 4, (6 : ℝ) = 24 := by simp; norm_num
    rw [h2, h3] at h1
    linarith
  set c : ℝ := Real.sqrt (36 - Γ) with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hcsq : c ^ 2 = 36 - Γ := Real.sq_sqrt (by linarith)
  -- φ(r + E) − E ≤ E_* = 6 − √(36 − Γ), in the form 6 − E + √(36 − Γ) ≤ 2 m_A
  have hfin : 6 - E + c ≤ 2 * mA := by
    have h1 : (6 - E + c) ^ 2 ≤ (2 * mA) ^ 2 := by
      nlinarith [sq_nonneg (6 - E - c)]
    exact (pow_le_pow_iff_left₀ (by linarith) (by linarith) (by norm_num)).mp h1
  have h5 : (6 - mA) ^ 2 = 72 - 12 * mA - 6 * A := by
    have h6 : (6 - mA) ^ 2 = 36 - 12 * mA + mA ^ 2 := by ring
    rw [h6, hmAsq]
    ring
  rw [ht]
  rw [h5] at hx2
  have hA' : A = r + E := rfl
  linarith

end D4Packing.Rigidity
