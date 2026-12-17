/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Rigidity.Gap

/-!
# Moments of the roots, and the root cover

Real facts about the roots `u_i`: their inner products, their second moments and the identities
`Σ_u ⟨u, z⟩² = 6|z|²` and `Σ_u ⟨u, z⟩⁴ = 3|z|⁴` over the 24 roots. With them, the last step of the
proof of Lemma 5.8: every unit vector `z` has a root `u` with `⟨u, z⟩ ≥ 1/√2`
(`exists_root_dot_ge`).
-/

open Matrix Finset

namespace D4Packing.Rigidity

/-! ### Real facts about the roots -/

lemma u_dot (i j : Fin 24) :
    u i ⬝ᵥ u j = (dotL (U2L.getD i.val []) (U2L.getD j.val []) : ℝ) / 4 := by
  rw [← U2_gram i j]
  simp only [dotProduct, Fin.sum_univ_four, u]
  push_cast
  ring

lemma u_unit (i : Fin 24) : u i ⬝ᵥ u i = 1 := by
  rw [u_dot, U2_norm]
  norm_num

lemma u_adj (i j : Fin 24) (h : adjZ i j) : u i ⬝ᵥ u j = 1 / 2 := by
  rw [u_dot]
  unfold adjZ at h
  rw [h]
  norm_num

lemma u_neg (i : Fin 24) (a : Fin 4) : u (negIdx i) a = - u i a := by
  simp only [u, U2_neg]
  push_cast
  ring

lemma u_sub (i j : Fin 24) (h : adjZ i j) (a : Fin 4) : u (sub j i) a = u j a - u i a := by
  simp only [u, U2_sub i j h]
  push_cast
  ring

lemma u_mom2 (a b : Fin 4) : ∑ i, u i a * u i b = if a = b then 6 else 0 := by
  have h := congrArg (Int.cast : ℤ → ℝ) (U2_mom2 a b)
  push_cast at h
  have h2 : ∑ i, u i a * u i b = (∑ i, (U2 i a : ℝ) * (U2 i b : ℝ)) / 4 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by simp only [u]; ring
  rw [h2, h]
  split_ifs <;> norm_num

theorem U2_mom4 : ∀ a b c d : Fin 4, (∑ i : Fin 24, U2 i a * U2 i b * U2 i c * U2 i d)
    = 16 * ((if a = b ∧ c = d then 1 else 0) + (if a = c ∧ b = d then 1 else 0)
      + (if a = d ∧ b = c then 1 else 0)) := by decide +kernel

lemma u_mom4 (a b c d : Fin 4) : ∑ i, u i a * u i b * u i c * u i d
    = (if a = b ∧ c = d then 1 else 0) + (if a = c ∧ b = d then 1 else 0)
      + (if a = d ∧ b = c then 1 else 0) := by
  have h := congrArg (Int.cast : ℤ → ℝ) (U2_mom4 a b c d)
  push_cast at h
  have h2 : ∑ i, u i a * u i b * u i c * u i d
      = (∑ i, (U2 i a : ℝ) * (U2 i b : ℝ) * (U2 i c : ℝ) * (U2 i d : ℝ)) / 16 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by simp only [u]; ring
  rw [h2, h]
  ring

lemma pow2_sum (z : Fin 4 → ℝ) : ∑ i, (u i ⬝ᵥ z) ^ 2 = 6 * (z ⬝ᵥ z) := by
  have h : ∀ i, (u i ⬝ᵥ z) ^ 2 = ∑ a, ∑ b, (u i a * u i b) * (z a * z b) := by
    intro i
    simp only [dotProduct, Fin.sum_univ_four]
    ring
  calc ∑ i, (u i ⬝ᵥ z) ^ 2 = ∑ a, ∑ b, (∑ i, u i a * u i b) * (z a * z b) := by
        simp only [h, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = 6 * (z ⬝ᵥ z) := by
        simp only [u_mom2, dotProduct, Fin.sum_univ_four]
        simp
        ring

lemma pow4_sum (z : Fin 4 → ℝ) : ∑ i, (u i ⬝ᵥ z) ^ 4 = 3 * (z ⬝ᵥ z) ^ 2 := by
  have h : ∀ i, (u i ⬝ᵥ z) ^ 4
      = ∑ a, ∑ b, ∑ c, ∑ d, (u i a * u i b * u i c * u i d) * (z a * z b * z c * z d) := by
    intro i
    simp only [dotProduct, Fin.sum_univ_four]
    ring
  calc ∑ i, (u i ⬝ᵥ z) ^ 4
      = ∑ a, ∑ b, ∑ c, ∑ d, (∑ i, u i a * u i b * u i c * u i d) * (z a * z b * z c * z d) := by
        simp only [h, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = 3 * (z ⬝ᵥ z) ^ 2 := by
        simp only [u_mom4, dotProduct, Fin.sum_univ_four]
        simp
        ring

lemma dot_sq_le (a b : Fin 4 → ℝ) : (a ⬝ᵥ b) ^ 2 ≤ (a ⬝ᵥ a) * (b ⬝ᵥ b) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  simp only [pow_two] at h ⊢
  exact h

lemma dot_self_nonneg (a : Fin 4 → ℝ) : 0 ≤ a ⬝ᵥ a :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)

/-! ### The root cover -/

/-- The last step of the proof of Lemma 5.8: every unit vector `z` has a root `u` with
`⟨u, z⟩ ≥ 1/√2`, stated as `⟨u, z⟩ ≥ 0` and `⟨u, z⟩² ≥ 1/2`. The paper reads it off
`max_u ⟨u, z⟩ = max{‖z‖_∞, ‖z‖₁/2}`; here it follows from the moments: if every `⟨u, z⟩²` were
below `1/2`, then `Σ_u ⟨u, z⟩⁴ < ½ Σ_u ⟨u, z⟩²`, against `3 = ½ · 6`. -/
theorem exists_root_dot_ge (z : Fin 4 → ℝ) (hz : z ⬝ᵥ z = 1) :
    ∃ i, 0 ≤ u i ⬝ᵥ z ∧ 1 / 2 ≤ (u i ⬝ᵥ z) ^ 2 := by
  have h2 : ∑ i, (u i ⬝ᵥ z) ^ 2 = 6 := by rw [pow2_sum, hz]; norm_num
  have h4 : ∑ i, (u i ⬝ᵥ z) ^ 4 = 3 := by rw [pow4_sum, hz]; norm_num
  have hex : ∃ i, 1 / 2 ≤ (u i ⬝ᵥ z) ^ 2 := by
    by_contra hcon
    push Not at hcon
    have hterm : ∀ i, 0 ≤ 1 / 2 * (u i ⬝ᵥ z) ^ 2 - (u i ⬝ᵥ z) ^ 4 := by
      intro i
      nlinarith [hcon i, sq_nonneg (u i ⬝ᵥ z)]
    have hsum0 : ∑ i, (1 / 2 * (u i ⬝ᵥ z) ^ 2 - (u i ⬝ᵥ z) ^ 4) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h2, h4]
      norm_num
    have hz0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hterm i)).mp hsum0
    have hall : ∀ i, (u i ⬝ᵥ z) ^ 2 = 0 := by
      intro i
      have h := hz0 i (Finset.mem_univ i)
      have hfac : (u i ⬝ᵥ z) ^ 2 * (1 / 2 - (u i ⬝ᵥ z) ^ 2) = 0 := by
        rw [← h]
        ring
      rcases mul_eq_zero.mp hfac with h' | h'
      · exact h'
      · linarith [hcon i]
    rw [Finset.sum_congr rfl fun i _ => hall i] at h2
    simp at h2
  obtain ⟨i, hi⟩ := hex
  rcases le_total 0 (u i ⬝ᵥ z) with h | h
  · exact ⟨i, h, hi⟩
  · have hneg : u (negIdx i) ⬝ᵥ z = - (u i ⬝ᵥ z) := by
      simp only [dotProduct, u_neg, neg_mul, Finset.sum_neg_distrib]
    refine ⟨negIdx i, by rw [hneg]; linarith, ?_⟩
    rw [hneg, neg_sq]
    exact hi

end D4Packing.Rigidity
