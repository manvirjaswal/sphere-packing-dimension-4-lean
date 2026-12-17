/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Rigidity.Rigidity

/-!
# The spectral gap of the rigidity operator

For a displacement `v` orthogonal to the six infinitesimal rotations, `‖Mv‖² ≥ ‖v‖² − ‖radial part
of v‖²`, the norm of `Mv` taken over the 96 edges (`edgeSum` counts each edge twice). This is what
the proof of Lemma 5.4 takes from the eigenvalues of `MᵗM`: the least nonzero eigenvalue is `1`.
Also the kernel of `M`, spanned by the radial moves and the rotations.
-/

open Matrix Finset

namespace D4Packing.Rigidity

theorem lam2_zero : ∀ k : Fin 96, k.val < 30 → lam2 k.val = 0 := by decide +kernel

theorem lam2_ge : ∀ k : Fin 96, 30 ≤ k.val → 2 ≤ lam2 k.val := by decide +kernel

lemma sum_two {a b : Fin 4} (hab : a ≠ b) (X Y : ℝ) (f : Fin 4 → ℝ) :
    ∑ c, (if c = a then X else if c = b then Y else 0) * f c = X * f a + Y * f b := by
  have h : ∀ c, (if c = a then X else if c = b then Y else 0) * f c
      = (if c = a then X * f c else 0) + (if c = b then Y * f c else 0) := by
    intro c
    by_cases h1 : c = a
    · subst h1
      simp [hab]
    · by_cases h2 : c = b
      · subst h2
        simp [h1]
      · simp [h1, h2]
  rw [Finset.sum_congr rfl fun c _ => h c, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq']
  simp

/-- The coefficient of `v` on the radial move at the root `k` is `2⟨u_k, v_k⟩`. -/
lemma coef_radial (v : Fin 24 → Fin 4 → ℝ) (k : Fin 24) : coef v k.val = 2 * (u k ⬝ᵥ v k) := by
  obtain ⟨-, hB⟩ := B_radial k
  unfold coef
  have h : ∀ i : Fin 24, ∑ a, (Bz k.val i a : ℝ) * v i a
      = if i = k then ∑ a, (U2 k a : ℝ) * v i a else 0 := by
    intro i
    simp only [hB]
    split_ifs with h <;> simp
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  simp only [dotProduct, u, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- The coefficient of `v` on a rotation vanishes when `Σ_i v_i u_iᵗ` is symmetric. -/
lemma coef_rot (v : Fin 24 → Fin 4 → ℝ)
    (hrot : ∀ a b : Fin 4, ∑ i, (u i b * v i a - u i a * v i b) = 0) (r : Fin 6) :
    coef v (24 + r.val) = 0 := by
  obtain ⟨a, b, hab, hB⟩ := B_rot r
  unfold coef
  have h : ∀ i : Fin 24, ∑ c, (Bz (24 + r.val) i c : ℝ) * v i c
      = 2 * (u i b * v i a - u i a * v i b) := by
    intro i
    have hc : ∀ c, (Bz (24 + r.val) i c : ℝ)
        = if c = a then (U2 i b : ℝ) else if c = b then -(U2 i a : ℝ) else 0 := by
      intro c
      rw [hB]
      split_ifs <;> simp
    simp only [hc]
    rw [sum_two hab]
    simp only [u]
    ring
  rw [Finset.sum_congr rfl fun i _ => h i, ← Finset.mul_sum, hrot a b, mul_zero]

/-- The spectral gap, the step `‖Me‖² ≥ d² − P/4` of the proof of Lemma 5.4: if `v` is
orthogonal to the infinitesimal rotations, then `Σ_edges (Mv)² ≥ Σ_i |v_i|² − Σ_i ⟨u_i, v_i⟩²`
(both sides doubled here). -/
theorem gap (v : Fin 24 → Fin 4 → ℝ)
    (hrot : ∀ a b : Fin 4, ∑ i, (u i b * v i a - u i a * v i b) = 0) :
    2 * (∑ i, v i ⬝ᵥ v i - ∑ i, (u i ⬝ᵥ v i) ^ 2) ≤ edgeSum (fun i j => Mop v i j ^ 2) := by
  obtain ⟨h1, h2⟩ := spectral v
  rw [h1, h2]
  set T : ℕ → ℝ := fun k => ((lam2 k : ℝ) - 2) * (coef v k ^ 2 / dz k) with hT
  have hsum : ∑ k : Fin 96, (lam2 k.val : ℝ) * (coef v k.val ^ 2 / dz k.val)
      - 2 * ∑ k : Fin 96, coef v k.val ^ 2 / dz k.val = ∑ k ∈ range 96, T k := by
    rw [Finset.sum_range, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp only [hT]; ring
  have hsplit : ∑ k ∈ range 96, T k = ∑ k ∈ range 24, T k + ∑ j ∈ range 72, T (24 + j) := by
    rw [show (96 : ℕ) = 24 + 72 from rfl, Finset.sum_range_add]
  have hrad : ∑ k ∈ range 24, T k = -2 * ∑ i : Fin 24, (u i ⬝ᵥ v i) ^ 2 := by
    rw [Finset.sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    obtain ⟨hd, -⟩ := B_radial k
    have hl : lam2 k.val = 0 := lam2_zero ⟨k.val, by omega⟩ (by have := k.isLt; simp only; omega)
    simp only [hT, hl, hd, coef_radial]
    push_cast
    ring
  have hrest : 0 ≤ ∑ j ∈ range 72, T (24 + j) := by
    refine Finset.sum_nonneg fun j hj => ?_
    rw [Finset.mem_range] at hj
    by_cases h6 : j < 6
    · have := coef_rot v hrot ⟨j, h6⟩
      simp only at this
      simp only [hT]
      rw [this]
      simp
    · have hl := lam2_ge ⟨24 + j, by omega⟩ (by simp only; omega)
      have hd := dz_pos ⟨24 + j, by omega⟩
      simp only at hl hd
      simp only [hT]
      apply mul_nonneg
      · have : (2 : ℝ) ≤ lam2 (24 + j) := by exact_mod_cast hl
        linarith
      · apply div_nonneg (sq_nonneg _)
        exact_mod_cast hd.le
  linarith [hsum, hsplit, hrad, hrest]

end D4Packing.Rigidity
