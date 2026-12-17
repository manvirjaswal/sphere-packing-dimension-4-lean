/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Positivity.Zonal.Tensor

/-!
# The trace `tr(S k * tp k g) = k! U_k(t)`

`U_k` are the Chebyshev polynomials of the second kind. For a complex `2 × 2` matrix `g` with
`g + gᴴ = 2t · 1`, `tr g = 2t` and `det g = 1`, as for the matrices of `Quat.lean`,
`tr(S k * tp k g) = k! U_k(t)` (`trace_S_tp`): `g` is unitarily diagonalizable with eigenvalues `a`,
`b` such that `ab = 1` and `a + b = 2t`, and then `Σ_{m ≤ k} a^m b^(k − m) = U_k(t)` (`hk_eq_Uk`).
-/

namespace D4Packing.KernelPSD
open Finset

/-- The Chebyshev polynomials of the second kind: `U_0 = 1`, `U_1 = 2x`,
`U_(k+2) = 2x U_(k+1) − U_k` (the same recurrence as `D4Packing.TwoClass.Uk`). -/
def Uk : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => 2 * x
  | k + 2, x => 2 * x * Uk (k + 1) x - Uk k x

theorem hk_zero (a b : ℂ) : hk a b 0 = 1 := by
  simp [hk]

theorem hk_succ (a b : ℂ) (k : ℕ) : hk a b (k + 1) = b * hk a b k + a ^ (k + 1) := by
  unfold hk
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have e : k + 1 - m = (k - m) + 1 := by omega
  rw [e, pow_succ]
  ring

/-- If `ab = 1` and `a + b = 2t`, then `Σ_{m ≤ k} a^m b^(k − m) = U_k(t)` (with the next value of
`k`, for the induction). -/
theorem hk_eq_Uk (a b : ℂ) (t : ℝ) (hab : a * b = 1) (hs : a + b = 2 * (t : ℂ)) :
    ∀ k : ℕ, hk a b k = ((Uk k t : ℝ) : ℂ) ∧ hk a b (k + 1) = ((Uk (k + 1) t : ℝ) : ℂ) := by
  intro k
  induction k with
  | zero =>
    refine ⟨by simp [hk_zero, Uk], ?_⟩
    rw [hk_succ, hk_zero]
    simp only [Uk]
    push_cast
    linear_combination hs
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have h2 := hk_succ a b (k + 1)
    have h1 := hk_succ a b k
    simp only [Uk]
    push_cast
    linear_combination h2 - a * h1 + hk a b (k + 1) * hs + 2 *
        (t : ℂ) * ih.2 - hk a b k * hab - ih.1


theorem trace_S_tp (k : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ)
    (h1 : g + g.conjTranspose = (2 * (t : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (h2 : g.trace = 2 * (t : ℂ)) (h3 : g.det = 1) :
    Matrix.trace (S k * tp k g) = (k.factorial : ℂ) * ((Uk k t : ℝ) : ℂ) := by
  obtain ⟨H, hHdef⟩ : ∃ H : Matrix (Fin 2) (Fin 2) ℂ,
      H = (-(Complex.I / 2)) • (g - g.conjTranspose) := ⟨_, rfl⟩
  have hH : H.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hHdef, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_conjTranspose]
    have e : star (-(Complex.I / 2)) = Complex.I / 2 := by
      apply Complex.ext
      · simp
      · simp
        norm_num
    rw [e]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hg : g = (t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Complex.I • H := by
    have e : Complex.I • H = (1 / 2 : ℂ) • (g - g.conjTranspose) := by
      rw [hHdef, smul_smul]
      congr 1
      linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I
    have e2 : (t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = (1 / 2 : ℂ) • (g + g.conjTranspose) := by
      rw [h1, smul_smul]
      congr 1
      ring
    rw [e, e2, ← smul_add]
    have e3 : g + g.conjTranspose + (g - g.conjTranspose) = (2 : ℂ) • g := by
      rw [two_smul]
      abel
    rw [e3, smul_smul]
    norm_num
  obtain ⟨V, Vs, Λ, hVVs, hVsV, hHV⟩ : ∃ (V Vs : Matrix (Fin 2) (Fin 2) ℂ) (Λ : Fin 2 → ℂ),
      V * Vs = 1 ∧ Vs * V = 1 ∧ H = V * Matrix.diagonal Λ * Vs := by
    refine ⟨(hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ),
      star (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ), RCLike.ofReal ∘ hH.eigenvalues, ?_,
          ?_, ?_⟩
    · exact Unitary.coe_mul_star_self _
    · exact Unitary.coe_star_mul_self _
    · exact hH.spectral_theorem
  obtain ⟨D, hD⟩ : ∃ D : Fin 2 → ℂ, D = fun i => (t : ℂ) + Complex.I * Λ i := ⟨_, rfl⟩
  have hgD : g = V * Matrix.diagonal D * Vs := by
    have e : Matrix.diagonal D
        = (t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Complex.I • Matrix.diagonal Λ := by
      rw [hD]
      ext i j
      by_cases h : i = j
      · subst h
        simp
      · simp [h]
    rw [e]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [hVVs, ← hHV]
    exact hg
  have htr : Matrix.trace (S k * tp k g) = Matrix.trace (S k * tp k (Matrix.diagonal D)) := by
    rw [hgD, tp_mul, tp_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, S_tp_comm k V,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← tp_mul, hVsV, tp_one,
      Matrix.one_mul]
  have hsum : D 0 + D 1 = 2 * (t : ℂ) := by
    rw [← h2, hgD, Matrix.trace_mul_cycle, hVsV, Matrix.one_mul, Matrix.trace_diagonal,
      Fin.sum_univ_two]
  have hprod : D 0 * D 1 = 1 := by
    have hdV : V.det * Vs.det = 1 := by
      rw [← Matrix.det_mul, hVVs, Matrix.det_one]
    have e : g.det = D 0 * D 1 := by
      rw [hgD, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two]
      linear_combination (D 0 * D 1) * hdV
    rw [← e, h3]
  rw [htr, trace_S_tp_diagonal, (hk_eq_Uk (D 0) (D 1) t hprod hsum k).1]

end D4Packing.KernelPSD
