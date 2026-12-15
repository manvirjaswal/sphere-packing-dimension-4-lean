/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.PsiLowerBound

/-!
# A power of an affine function integrated along a segment

`∫₀¹ (A(1−s) + Bs)ʲ ds = (Σ_{k ≤ j} A^(j−k) Bᵏ)/(j+1)`: the step of Appendix A.3 where
"integrating along a segment" gives `𝔼[zʲ | ω] = T₃ʲ S_j(r)/(j+1)`, used for (2.5).
-/

namespace D4Packing.Scalar

open Real Finset

/-- The step of Appendix A.3 that gives `𝔼[zʲ | ω] = T₃ʲ S_j(r)/(j+1)` by integrating along a
segment. -/
theorem int_lin_pow (A B : ℝ) (j : ℕ) :
    ∫ s in (0 : ℝ)..1, (A * (1 - s) + B * s) ^ j = (∑ k ∈ range (j + 1),
        A ^ (j - k) * B ^ k) / (j + 1) := by
  have hj : (0 : ℝ) < j + 1 := by positivity
  rcases eq_or_ne A B with h | h
  · subst h
    have e : ∀ s : ℝ, (A * (1 - s) + A * s) ^ j = A ^ j := fun s => by ring_nf
    simp_rw [e]
    have e2 : ∀ k ∈ range (j + 1), A ^ (j - k) * A ^ k = A ^ j := fun k hk => by
      rw [← pow_add]; congr 1; rw [mem_range] at hk; omega
    rw [sum_congr rfl e2, sum_const, card_range, intervalIntegral.integral_const]
    field_simp
    ring
  · have hBA : B - A ≠ 0 := sub_ne_zero.mpr h.symm
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
        (fun s =>
            (A * (1 - s) + B * s) ^ (j + 1) / ((j + 1) * (B - A))) ((A * (1 - s) + B * s) ^
            j) s := by
      intro s _
      have h1 : HasDerivAt (fun s => A * (1 - s) + B * s) (B - A) s := by
        have h0 := ((hasDerivAt_id' s).const_mul (B - A)).const_add A
        have e : (fun s => A * (1 - s) + B * s) = (fun x => A + (B - A) * x) := by funext x; ring
        rw [e]; simpa using h0
      have h2 := (h1.pow (j + 1)).div_const ((j + 1) * (B - A))
      convert h2 using 1
      push_cast
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (by apply Continuous.intervalIntegrable; fun_prop)]
    simp only [sub_zero, mul_one, mul_zero, add_zero, zero_add, sub_self, one_mul]
    have hg := Commute.geom_sum₂_mul (Commute.all B A) (j + 1)
    rw [div_sub_div_same, ← hg, div_eq_div_iff (mul_ne_zero hj.ne' hBA) hj.ne']
    have e3 : ∑ i ∈ range (j + 1), B ^ i * A ^ (j + 1 - 1 - i) = ∑ k ∈ range (j + 1), A ^ (j -
        k) * B ^ k := by
      apply sum_congr rfl; intro k _; rw [show j + 1 - 1 - k = j - k by omega]; ring
    rw [e3]; ring

end D4Packing.Scalar
