/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import Mathlib.GroupTheory.Perm.DomMulAct

/-!
# Tensor powers of `2 × 2` complex matrices and the symmetrizer

`tp k g` is the matrix of `g^{⊗k}` on `(ℂ²)^{⊗k}`, indexed by the maps `Fin k → Fin 2`, and `S k` is
the sum of the `k!` permutation matrices of the tensor factors. The file proves that `tp k` is
multiplicative, sends `1` to `1` and commutes with the conjugate transpose and with `S k`, that
`S k` is self-adjoint with `S k * S k = k! • S k`, and that
`tr(S k * tp k g) = k! Σ_{m ≤ k} d₀^m d₁^(k − m)` for `g = diag(d₀, d₁)` (`trace_S_tp_diagonal`).
-/

namespace D4Packing.KernelPSD
open Finset

/-- The index set of the `k`-th tensor power of `ℂ²`. -/
abbrev W (k : ℕ) := Fin k → Fin 2

/-- The matrix of `g^{⊗k}`: its `(s, t)` entry is `∏ i, g (s i) (t i)`. -/
def tp (k : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (W k) (W k) ℂ :=
  Matrix.of fun s t => ∏ i, g (s i) (t i)

theorem tp_apply (k : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) (s t : W k) :
    tp k g s t = ∏ i, g (s i) (t i) := rfl

theorem tp_mul (k : ℕ) (g h : Matrix (Fin 2) (Fin 2) ℂ) : tp k (g * h) = tp k g * tp k h := by
  ext s t
  simp only [tp_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.prod_mul_distrib]

theorem tp_one (k : ℕ) : tp k (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext s t
  rw [tp_apply]
  by_cases h : s = t
  · subst h
    simp
  · rw [Matrix.one_apply_ne h]
    obtain ⟨i, hi⟩ : ∃ i, s i ≠ t i := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

theorem tp_conjTranspose (k : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    tp k g.conjTranspose = (tp k g).conjTranspose := by
  ext s t
  simp only [tp_apply, Matrix.conjTranspose_apply, star_prod]

theorem tp_diagonal (k : ℕ) (d : Fin 2 → ℂ) (s t : W k) :
    tp k (Matrix.diagonal d) s t = if s = t then ∏ i, d (s i) else 0 := by
  rw [tp_apply]
  by_cases h : s = t
  · subst h
    simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, s i ≠ t i := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne d hi)

/-! ## Permutation matrices and the symmetrizer -/

/-- The permutation matrix of `π` on the tensor factors: `(R k π) s t = 1` if `t ∘ π = s`, else
`0`. -/
def R (k : ℕ) (π : Equiv.Perm (Fin k)) : Matrix (W k) (W k) ℂ :=
  Matrix.of fun s t => if t ∘ π = s then 1 else 0

theorem R_apply (k : ℕ) (π : Equiv.Perm (Fin k)) (s t : W k) :
    R k π s t = if t ∘ π = s then 1 else 0 := rfl

/-- The sum of all permutation matrices (`k!` times the projection on the symmetric tensors). -/
def S (k : ℕ) : Matrix (W k) (W k) ℂ := ∑ π : Equiv.Perm (Fin k), R k π

theorem R_mul (k : ℕ) (π : Equiv.Perm (Fin k)) (M : Matrix (W k) (W k) ℂ) (s t : W k) :
    (R k π * M) s t = M (s ∘ π.symm) t := by
  simp only [Matrix.mul_apply, R_apply]
  rw [Finset.sum_eq_single (s ∘ π.symm)]
  · have e : (s ∘ π.symm) ∘ π = s := by
      funext i
      simp
    rw [ite_eq_left e, one_mul]
  · intro r _ hr
    have e : ¬ r ∘ π = s := by
      intro h
      apply hr
      rw [← h]
      funext i
      simp
    rw [ite_eq_right e, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem mul_R (k : ℕ) (π : Equiv.Perm (Fin k)) (M : Matrix (W k) (W k) ℂ) (s t : W k) :
    (M * R k π) s t = M s (t ∘ π) := by
  simp only [Matrix.mul_apply, R_apply]
  rw [Finset.sum_eq_single (t ∘ π)]
  · rw [ite_eq_left rfl, mul_one]
  · intro r _ hr
    rw [ite_eq_right (fun h => hr h.symm), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem R_tp_comm (k : ℕ) (π : Equiv.Perm (Fin k)) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    R k π * tp k g = tp k g * R k π := by
  ext s t
  rw [R_mul, mul_R, tp_apply, tp_apply]
  have h := Equiv.prod_comp π (fun i => g (s (π.symm i)) (t i))
  simp only [Equiv.symm_apply_apply] at h
  simp only [Function.comp_apply]
  exact h.symm

theorem S_tp_comm (k : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) : S k * tp k g = tp k g * S k := by
  unfold S
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun π _ => R_tp_comm k π g

theorem R_conjTranspose (k : ℕ) (π : Equiv.Perm (Fin k)) : (R k π).conjTranspose = R k π⁻¹ := by
  ext s t
  simp only [Matrix.conjTranspose_apply, R_apply]
  have h : (s ∘ π = t) ↔ (t ∘ (π⁻¹ : Equiv.Perm (Fin k)) = s) := by
    constructor
    · intro h
      rw [← h]
      funext i
      simp
    · intro h
      rw [← h]
      funext i
      simp
  by_cases h1 : s ∘ π = t
  · rw [ite_eq_left h1, ite_eq_left (h.1 h1), star_one]
  · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 (h.2 h2)), star_zero]

theorem R_mul_R (k : ℕ) (π ρ : Equiv.Perm (Fin k)) : R k π * R k ρ = R k (ρ * π) := by
  ext s t
  rw [R_mul, R_apply, R_apply]
  have h : (t ∘ ρ = s ∘ π.symm) ↔ (t ∘ (ρ * π : Equiv.Perm (Fin k)) = s) := by
    constructor
    · intro h
      funext i
      have := congrFun h (π i)
      simpa using this
    · intro h
      rw [← h]
      funext i
      simp
  by_cases h1 : t ∘ ρ = s ∘ π.symm
  · rw [ite_eq_left h1, ite_eq_left (h.1 h1)]
  · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 (h.2 h2))]

theorem S_conjTranspose (k : ℕ) : (S k).conjTranspose = S k := by
  unfold S
  rw [Matrix.conjTranspose_sum]
  simp only [R_conjTranspose]
  exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin k))) (fun π => R k π)

theorem S_mul_S (k : ℕ) : S k * S k = (k.factorial : ℂ) • S k := by
  have h : ∀ π : Equiv.Perm (Fin k), R k π * S k = S k := by
    intro π
    unfold S
    rw [Finset.mul_sum]
    simp only [R_mul_R]
    exact Equiv.sum_comp (Equiv.mulRight π) (fun σ => R k σ)
  have h2 : S k * S k = ∑ _π : Equiv.Perm (Fin k), S k := by
    conv_lhs => rw [show S k = ∑ π : Equiv.Perm (Fin k), R k π from rfl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun π _ => h π
  rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ]

/-! ## The trace at a diagonal matrix -/

/-- The number of tensor factors where `s` takes the value `0`. -/
def n0 {k : ℕ} (s : W k) : ℕ := (Finset.univ.filter fun i => s i = 0).card

/-- `Σ_{m ≤ k} a^m b^(k−m)`. -/
def hk (a b : ℂ) (k : ℕ) : ℂ := ∑ m ∈ Finset.range (k + 1), a ^ m * b ^ (k - m)

theorem card_not0 {k : ℕ} (s : W k) : (Finset.univ.filter fun i => ¬ s i = 0).card = k - n0 s := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
    (fun i => s i = 0)
  rw [Finset.card_univ, Fintype.card_fin] at h
  unfold n0
  omega

theorem card_eq1 {k : ℕ} (s : W k) : (Finset.univ.filter fun i => s i = 1).card = k - n0 s := by
  rw [← card_not0]
  congr 1
  refine Finset.filter_congr fun i _ => ?_
  have h : ∀ a : Fin 2, a = 1 ↔ ¬ a = 0 := by decide
  exact h (s i)

theorem S_apply (k : ℕ) (s t : W k) :
    S k s t = ∑ π : Equiv.Perm (Fin k), if t ∘ π = s then (1 : ℂ) else 0 := by
  unfold S
  rw [Matrix.sum_apply]
  rfl

/-- The diagonal entry of `S k` at `s` is the number of permutations fixing `s`. -/
theorem S_diag (k : ℕ) (s : W k) :
    S k s s = (((n0 s).factorial * (k - n0 s).factorial : ℕ) : ℂ) := by
  rw [S_apply, Finset.sum_boole]
  congr 1
  have h1 : (Finset.univ.filter fun π : Equiv.Perm (Fin k) => s ∘ π = s).card
      = Fintype.card {g : Equiv.Perm (Fin k) // s ∘ g = s} := (Fintype.card_subtype _).symm
  rw [h1, DomMulAct.stabilizer_card s, Fin.prod_univ_two, Fintype.card_subtype,
      Fintype.card_subtype,
    card_eq1]
  rfl

theorem prod_d (k : ℕ) (d : Fin 2 → ℂ) (s : W k) :
    ∏ i, d (s i) = d 0 ^ n0 s * d 1 ^ (k - n0 s) := by
  have h : ∀ a : Fin 2, d a = if a = 0 then d 0 else d 1 := by
    intro a
    fin_cases a <;> simp
  rw [Finset.prod_congr rfl (fun i _ => h (s i)), Finset.prod_ite, Finset.prod_const,
    Finset.prod_const, card_not0]
  rfl

theorem trace_S_diag (k : ℕ) (d : Fin 2 → ℂ) :
    Matrix.trace (S k * tp k (Matrix.diagonal d)) = ∑ s : W k, S k s s * ∏ i, d (s i) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, tp_diagonal]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single s]
  · rw [ite_eq_left rfl]
  · intro r _ hr
    rw [ite_eq_right hr, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The maps `Fin k → Fin 2` correspond to the subsets of `Fin k` (the fibre of `0`). -/
def toSet (k : ℕ) : W k ≃ Finset (Fin k) where
  toFun s := Finset.univ.filter fun i => s i = 0
  invFun T := fun i => if i ∈ T then 0 else 1
  left_inv s := by
    funext i
    by_cases h : s i = 0
    · simp [h]
    · have h1 : ∀ a : Fin 2, ¬ a = 0 → a = 1 := by decide
      simp [h1 _ h]
  right_inv T := by
    ext i
    by_cases h : i ∈ T <;> simp [h]

theorem sum_n0 (k : ℕ) (F : ℕ → ℂ) :
    ∑ s : W k, F (n0 s) = ∑ m ∈ Finset.range (k + 1), (k.choose m : ℂ) * F m := by
  have h1 : ∑ s : W k, F (n0 s) = ∑ T : Finset (Fin k), F T.card :=
    Fintype.sum_equiv (toSet k) _ _ (fun s => rfl)
  have h2 : ∑ T : Finset (Fin k), F T.card = ∑ T ∈ (Finset.univ : Finset (Fin k)).powerset,
      F T.card := by
    rw [Finset.powerset_univ]
  rw [h1, h2, Finset.sum_powerset_apply_card, Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [nsmul_eq_mul]

/-- The trace of `S k * tp k g` for a diagonal `g`, from which `Char.lean` computes it for every `g`
of `Quat.lean`. -/
theorem trace_S_tp_diagonal (k : ℕ) (d : Fin 2 → ℂ) :
    Matrix.trace (S k * tp k (Matrix.diagonal d)) = (k.factorial : ℂ) * hk (d 0) (d 1) k := by
  rw [trace_S_diag]
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℂ,
      F = fun m : ℕ => ((m.factorial * (k - m).factorial : ℕ) : ℂ) * (d 0 ^ m * d 1 ^ (k - m)) :=
    ⟨_, rfl⟩
  have h : ∀ s : W k, S k s s * ∏ i, d (s i) = F (n0 s) := by
    intro s
    rw [S_diag, prod_d, hF]
  rw [Finset.sum_congr rfl (fun s _ => h s), sum_n0 k F, hF]
  beta_reduce
  unfold hk
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have e : (k.choose m : ℂ) * ((m.factorial * (k - m).factorial : ℕ) : ℂ) = (k.factorial : ℂ) := by
    rw [← Nat.cast_mul, ← Nat.mul_assoc, Nat.choose_mul_factorial_mul_factorial hm']
  rw [← e]
  ring

end D4Packing.KernelPSD
