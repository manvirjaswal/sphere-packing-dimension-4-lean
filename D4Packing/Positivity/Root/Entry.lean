/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Positivity.Zonal.Tensor

/-!
# One diagonal entry of the symmetrized tensor power

With `s0 k = (0, …, 0, 1, …, 1)` (`k` zeros, then `k` ones) in `W (k + k)`, `entry_s0` computes
`(S (k + k) * tp (k + k) g) (s0 k) (s0 k) = (k!)² Σ_{m ≤ k} C(k, m)² (g₀₀ g₁₁)^m (g₁₀ g₀₁)^(k − m)`,
by counting permutations: the entry `S k s t` is `n0(s)! (k − n0(s))!` if `s` and `t` have the same
number `n0` of zeros, and `0` otherwise.
-/

namespace D4Packing.KernelPSD
open Finset

theorem S_mul_R (k : ℕ) (π : Equiv.Perm (Fin k)) : S k * R k π = S k := by
  unfold S
  rw [Finset.sum_mul]
  simp only [R_mul_R]
  exact Equiv.sum_comp (Equiv.mulLeft π) (fun σ => R k σ)

theorem n0_eq_sum {k : ℕ} (s : W k) : n0 s = ∑ i, if s i = 0 then 1 else 0 := by
  unfold n0
  rw [Finset.card_filter]

/-- Permuting the tensor factors does not change the number of zeros. -/
theorem n0_comp {k : ℕ} (t : W k) (π : Equiv.Perm (Fin k)) : n0 (t ∘ π) = n0 t := by
  rw [n0_eq_sum, n0_eq_sum]
  exact Equiv.sum_comp π (fun i => if t i = 0 then 1 else 0)

/-- Two maps with the same number of zeros differ by a permutation of the tensor factors. -/
theorem exists_perm {k : ℕ} (s t : W k) (h : n0 t = n0 s) :
    ∃ π : Equiv.Perm (Fin k), t ∘ π = s := by
  have e1 : Fintype.card {i // s i = 0} = Fintype.card {i // t i = 0} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact h.symm
  have e2 : Fintype.card {i // ¬ s i = 0} = Fintype.card {i // ¬ t i = 0} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, card_not0, card_not0, h]
  obtain ⟨f1⟩ := Fintype.card_eq.mp e1
  obtain ⟨f2⟩ := Fintype.card_eq.mp e2
  refine ⟨Equiv.subtypeCongr f1 f2, ?_⟩
  funext i
  have h01 : ∀ a : Fin 2, ¬ a = 0 → a = 1 := by decide
  by_cases hi : s i = 0
  · have e : (Equiv.subtypeCongr f1 f2) i = (f1 ⟨i, hi⟩ : Fin k) := by
      simp [Equiv.subtypeCongr, hi]
    rw [Function.comp_apply, e, hi]
    exact (f1 ⟨i, hi⟩).2
  · have e : (Equiv.subtypeCongr f1 f2) i = (f2 ⟨i, hi⟩ : Fin k) := by
      simp [Equiv.subtypeCongr, hi]
    rw [Function.comp_apply, e, h01 _ hi]
    exact h01 _ (f2 ⟨i, hi⟩).2

/-- The entry of `S k` at two maps with the same number of zeros. -/
theorem S_apply_of_n0 (k : ℕ) (s t : W k) (h : n0 t = n0 s) :
    S k s t = (((n0 s).factorial * (k - n0 s).factorial : ℕ) : ℂ) := by
  obtain ⟨π, hπ⟩ := exists_perm s t h
  have e : (S k * R k π) s t = S k s (t ∘ π) := mul_R k π (S k) s t
  rw [S_mul_R, hπ] at e
  rw [e, S_diag]

/-- The entry of `S k` at two maps with different numbers of zeros. -/
theorem S_apply_of_ne (k : ℕ) (s t : W k) (h : n0 t ≠ n0 s) : S k s t = 0 := by
  rw [S_apply]
  refine Finset.sum_eq_zero fun π _ => ?_
  rw [ite_eq_right]
  intro hπ
  apply h
  rw [← hπ, n0_comp]

/-- The index `(0, …, 0, 1, …, 1)`: `k` zeros, then `k` ones. -/
def s0 (k : ℕ) : W (k + k) :=
  Fin.append (fun _ : Fin k => (0 : Fin 2)) (fun _ : Fin k => (1 : Fin 2))

theorem n0_append {k l : ℕ} (t1 : W k) (t2 : W l) :
    n0 (Fin.append t1 t2 : W (k + l)) = n0 t1 + n0 t2 := by
  rw [n0_eq_sum, n0_eq_sum, n0_eq_sum, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem n0_s0 (k : ℕ) : n0 (s0 k) = k := by
  unfold s0
  rw [n0_append, n0_eq_sum, n0_eq_sum]
  simp

theorem tp_append (k : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) (t1 t2 : W k) :
    tp (k + k) g (Fin.append t1 t2) (s0 k)
      = (g 0 0 ^ n0 t1 * g 1 0 ^ (k - n0 t1)) * (g 0 1 ^ n0 t2 * g 1 1 ^ (k - n0 t2)) := by
  have h1 : ∏ i, g (t1 i) 0 = g 0 0 ^ n0 t1 * g 1 0 ^ (k - n0 t1) := prod_d k (fun a => g a 0) t1
  have h2 : ∏ i, g (t2 i) 1 = g 0 1 ^ n0 t2 * g 1 1 ^ (k - n0 t2) := prod_d k (fun a => g a 1) t2
  rw [tp_apply, Fin.prod_univ_add]
  simp only [s0, Fin.append_left, Fin.append_right]
  rw [h1, h2]

/-- The entry that `RootMain.lean` identifies with `(k!)² H_k`. -/
theorem entry_s0 (k : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    (S (k + k) * tp (k + k) g) (s0 k) (s0 k)
      = ((k.factorial : ℂ)) ^ 2 * ∑ m ∈ Finset.range (k + 1),
          ((k.choose m : ℂ)) ^ 2 * (g 0 0 * g 1 1) ^ m * (g 1 0 * g 0 1) ^ (k - m) := by
  have hS : ∀ t : W (k + k),
      S (k + k) (s0 k) t = if n0 t = k then ((k.factorial : ℂ)) ^ 2 else 0 := by
    intro t
    by_cases h : n0 t = k
    · rw [ite_eq_left h, S_apply_of_n0 (k + k) (s0 k) t (by rw [h, n0_s0]), n0_s0]
      have e : k + k - k = k := by omega
      rw [e]
      push_cast
      ring
    · rw [ite_eq_right h, S_apply_of_ne (k + k) (s0 k) t (by rw [n0_s0]; exact h)]
  obtain ⟨F2, hF2⟩ : ∃ F2 : ℕ → ℕ → ℂ, F2 = fun m1 m2 =>
      (if m1 + m2 = k then ((k.factorial : ℂ)) ^ 2 else 0) *
        ((g 0 0 ^ m1 * g 1 0 ^ (k - m1)) * (g 0 1 ^ m2 * g 1 1 ^ (k - m2))) := ⟨_, rfl⟩
  have h1 : ∑ t : W (k + k), S (k + k) (s0 k) t * tp (k + k) g t (s0 k)
      = ∑ t1 : W k, ∑ t2 : W k, F2 (n0 t1) (n0 t2) := by
    rw [← Equiv.sum_comp (Fin.appendEquiv k k), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t1 _ => Finset.sum_congr rfl fun t2 _ => ?_
    have e : (Fin.appendEquiv k k) (t1, t2) = (Fin.append t1 t2 : W (k + k)) := rfl
    rw [e, hS, n0_append, tp_append, hF2]
  have h2 : ∀ t1 : W k, ∑ t2 : W k, F2 (n0 t1) (n0 t2)
      = ∑ m2 ∈ Finset.range (k + 1), (k.choose m2 : ℂ) * F2 (n0 t1) m2 :=
    fun t1 => sum_n0 k (F2 (n0 t1))
  have h3 : ∑ t1 : W k, ∑ t2 : W k, F2 (n0 t1) (n0 t2)
      = ∑ m1 ∈ Finset.range (k + 1), (k.choose m1 : ℂ) *
          ∑ m2 ∈ Finset.range (k + 1), (k.choose m2 : ℂ) * F2 m1 m2 := by
    rw [Finset.sum_congr rfl (fun t1 _ => h2 t1)]
    exact sum_n0 k (fun m1 => ∑ m2 ∈ Finset.range (k + 1), (k.choose m2 : ℂ) * F2 m1 m2)
  rw [Matrix.mul_apply, h1, h3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [Finset.sum_eq_single (k - m)]
  · have e1 : m + (k - m) = k := by omega
    have e2 : k - (k - m) = m := by omega
    simp only [hF2, e1, e2, ite_true, Nat.choose_symm hm']
    ring
  · intro m2 _ hne
    have e : ¬ m + m2 = k := by omega
    simp only [hF2, e, ite_false, mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

end D4Packing.KernelPSD
