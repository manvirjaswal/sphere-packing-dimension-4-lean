/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs

/-!
# The weighted row-sum bound

The bound of the class B certificates in the proof of Proposition 5.3 (Section D.6): for a symmetric
rational `R`, a positive vector `d̂` and `ρ_a ≥ (Σ_b |R_ab| d̂_b)/d̂_a`, every real `m` has
`mᵗRm ≥ −Σ_a ρ_a m_a²`, since `2|m_a m_b| ≤ (d̂_b/d̂_a) m_a² + (d̂_a/d̂_b) m_b²`.
-/

open Finset

namespace D4Packing.Capture.Files

lemma amgm_w (x y p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    |x| * |y| ≤ q / (2 * p) * x ^ 2 + p / (2 * q) * y ^ 2 := by
  have h := sq_nonneg (q * |x| - p * |y|)
  have hx : |x| ^ 2 = x ^ 2 := sq_abs x
  have hy : |y| ^ 2 = y ^ 2 := sq_abs y
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_add_div _ _ (by positivity) (by positivity),
    le_div_iff₀ (by positivity)]
  have e : (q * |x| - p * |y|) ^ 2 = q ^ 2 * x ^ 2 + p ^ 2 * y ^ 2 - 2 * p * q * (|x| * |y|) := by
    rw [sub_sq, mul_pow, mul_pow, hx, hy]; ring
  rw [e] at h
  nlinarith [h]

/-- The weighted row-sum bound `|mᵗRm| ≤ Σ_k (Σ_l |R_kl| d̂_l/d̂_k) m_k²` of Section D.6, in its
lower half. -/
theorem perron_bound {ι : Type*} [Fintype ι] (R : ι → ι → ℚ) (hR : ∀ a b, R a b = R b a) (d : ι → ℚ)
    (hd : ∀ a, 0 < d a) (ρ : ι → ℚ) (hρ : ∀ a, ∑ b, |R a b| * d b ≤ ρ a * d a) (m : ι → ℝ) :
    -∑ a, (ρ a : ℝ) * m a ^ 2 ≤ ∑ a, ∑ b, (R a b : ℝ) * m a * m b := by
  have hdr : ∀ a, (0 : ℝ) < d a := fun a => by exact_mod_cast hd a
  have h1 : |∑ a, ∑ b, (R a b : ℝ) * m a * m b| ≤
      ∑ a, ∑ b, |(R a b : ℝ)| *
          ((d b : ℝ) / (2 * d a) * m a ^ 2 + (d a : ℝ) / (2 * d b) * m b ^ 2) := by
    refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [abs_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (amgm_w _ _ _ _ (hdr a) (hdr b)) (abs_nonneg _)
  have h2 : ∑ a,
      ∑ b, |(R a b : ℝ)| * ((d b : ℝ) / (2 * d a) * m a ^ 2 + (d a : ℝ) / (2 * d b) * m b ^ 2) =
      ∑ a, m a ^ 2 / d a * ∑ b, |(R a b : ℝ)| * d b := by
    have hs : ∑ a, ∑ b, |(R a b : ℝ)| * ((d a : ℝ) / (2 * d b) * m b ^ 2) =
        ∑ a, ∑ b, |(R a b : ℝ)| * ((d b : ℝ) / (2 * d a) * m a ^ 2) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hR b a]
    simp only [mul_add, Finset.sum_add_distrib, hs]
    rw [← two_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have := (hdr a).ne'
    field_simp
  have h3 : ∑ a, m a ^ 2 / d a * ∑ b, |(R a b : ℝ)| * d b ≤ ∑ a, (ρ a : ℝ) * m a ^ 2 := by
    refine Finset.sum_le_sum fun a _ => ?_
    have hr : ∑ b, |(R a b : ℝ)| * (d b : ℝ) ≤ (ρ a : ℝ) * d a := by
      have := hρ a
      have : ((∑ b, |R a b| * d b : ℚ) : ℝ) ≤ ((ρ a * d a : ℚ) : ℝ) := by exact_mod_cast this
      push_cast at this
      exact this
    calc m a ^ 2 / d a * ∑ b, |(R a b : ℝ)| * d b ≤ m a ^ 2 / d a * ((ρ a : ℝ) * d a) :=
          mul_le_mul_of_nonneg_left hr (div_nonneg (sq_nonneg _) (hdr a).le)
      _ = (ρ a : ℝ) * m a ^ 2 := by have := (hdr a).ne'; field_simp
  have := (abs_le.mp (h1.trans (h2 ▸ h3))).1
  linarith

end D4Packing.Capture.Files
