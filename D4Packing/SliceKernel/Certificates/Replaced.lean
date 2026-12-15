/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib
import D4Packing.SliceKernel.Model
import D4Packing.SliceKernel.Code
import D4Packing.SliceKernel.Trivial

/-!
# The replaced trivial block

The step of the proof of Proposition 5.7 (Section D.6) for codes of exactly `N` points: the block
of the trivial representation may be replaced by `0 ⊕ D̂ + v_N bᵗ + b v_Nᵗ`, where `D̂ ⪰ 0`, `b` is
free and `v_N = −N e_(0,0,0) + e_(1,0,0)`; since `v_Nᵗψ̄ = |𝒞| − N` for `ψ̄ = Σ_{|J| ≤ 2} ψ(J)`, the
added terms contribute `2(|𝒞| − N) bᵗψ̄ = 0` (`added_total`), and the level-two inequality holds
(`prop_slices_level2_replaced`, and `prop_slices_level2_N24` for `N = 24`). The trivial block is
indexed by its 11 tuples `(0,0,0), (1,0,0), (2,0,0), (2,1,0), …, (2,8,0)`: row 0 is the index of the
empty set, row 1 that of the singletons.
-/

namespace D4Packing.SlicePolynomials
open Finset D4Packing.SliceKernel

noncomputable section

/-- The index tuples of the trivial block, in row order: `(0,0,0)`, `(1,0,0)`, then `(2, j, 0)` for
`j = 0, …, 8`. -/
def tup0 (t : Fin 11) : Tup :=
  if t.val = 0 then ⟨0, 0, 0⟩ else if t.val = 1 then ⟨1, 0, 0⟩ else ⟨2, t.val - 2, 0⟩

theorem tup0_k (t : Fin 11) : (tup0 t).k = 0 := by
  unfold tup0
  split_ifs <;> rfl

/-- `v_N = −N e_(0,0,0) + e_(1,0,0)`. -/
def vN (N : ℕ) (t : Fin 11) : ℝ := if t.val = 0 then -(N : ℝ) else if t.val = 1 then 1 else 0

/-- `0 ⊕ D̂`: the `10 × 10` matrix `D̂` on the rows and columns `1, …, 10`, zero on row and
column `0`. -/
def padD (Dh : Matrix (Fin 10) (Fin 10) ℝ) : Matrix (Fin 11) (Fin 11) ℝ :=
  fun t t' => Fin.cases 0 (fun i => Fin.cases 0 (fun j => Dh i j) t') t

/-- The replaced trivial block `0 ⊕ D̂ + v_N bᵗ + b v_Nᵗ`. -/
def replBlock (N : ℕ) (Dh : Matrix (Fin 10) (Fin 10) ℝ) (b : Fin 11 → ℝ) :
    Matrix (Fin 11) (Fin 11) ℝ :=
  fun t t' => padD Dh t t' + vN N t * b t' + b t * vN N t'

/-- The kernel of a level-two certificate: the blocks `F a` of the labels `a ∈ S` (signatures
`(l1 a, l2 a)`) and the trivial block given in replaced form by `D̂` and `b`:
`K(J, J') = Σ_{a ∈ S} ⟨F_a, Z_{λ(a)}(J, J')⟩ + ⟨0 ⊕ D̂ + v_N bᵗ + b v_Nᵗ, Z_{(0,0)}(J, J')⟩`. -/
def KernR {Λ : Type*} (S : Finset Λ) (l1 l2 : Λ → ℕ) (T : Λ → Type*) [∀ a, Fintype (T a)]
    (tup : ∀ a, T a → Tup) (F : ∀ a, Matrix (T a) (T a) ℝ) (N : ℕ) (Dh : Matrix (Fin 10) (Fin 10) ℝ)
    (b : Fin 11 → ℝ) (J J' : Sub2) : ℝ :=
  Kern S l1 l2 T tup F J J' + ∑ t, ∑ t', replBlock N Dh b t t' * Z 0 0 (tup0 t) (tup0 t') J J'

/-! ### The kinds of a set of at most two points -/

theorem ofFinset_kind (J : Finset R4) (h : J.card ≤ 2) :
    (J.card = 0 ∧ Sub2.ofFinset J = .empty) ∨ (J.card = 1 ∧ ∃ x, Sub2.ofFinset J = .single x) ∨
      (J.card = 2 ∧ ∃ x y, Sub2.ofFinset J = .pair x y) := by
  have hl := Finset.length_toList J
  unfold Sub2.ofFinset
  rcases hL : J.toList with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
  · rw [hL] at hl
    simp only [List.length_nil] at hl
    exact Or.inl ⟨hl.symm, rfl⟩
  · rw [hL] at hl
    simp only [List.length_cons, List.length_nil] at hl
    exact Or.inr (Or.inl ⟨by omega, x, rfl⟩)
  · rw [hL] at hl
    simp only [List.length_cons, List.length_nil] at hl
    exact Or.inr (Or.inr ⟨by omega, x, y, rfl⟩)
  · rw [hL] at hl
    simp only [List.length_cons] at hl
    omega

theorem psi0_empty_ofFinset (J : Finset R4) (h : J.card ≤ 2) :
    psi0 ⟨0, 0, 0⟩ (Sub2.ofFinset J) = if J.card = 0 then 1 else 0 := by
  rcases ofFinset_kind J h with ⟨hc, he⟩ | ⟨hc, x, he⟩ | ⟨hc, x, y, he⟩ <;> simp [he, hc, psi0]

theorem psi0_single_ofFinset (J : Finset R4) (h : J.card ≤ 2) :
    psi0 ⟨1, 0, 0⟩ (Sub2.ofFinset J) = if J.card = 1 then 1 else 0 := by
  rcases ofFinset_kind J h with ⟨hc, he⟩ | ⟨hc, x, he⟩ | ⟨hc, x, y, he⟩ <;> simp [he, hc, psi0]

/-- `ψ̄_(0,0,0) = 1`: the empty set is the only subset of size 0. -/
theorem psibar_empty (C : Finset R4) :
    ∑ J ∈ subs2 C, psi0 ⟨0, 0, 0⟩ (Sub2.ofFinset J) = 1 := by
  rw [Finset.sum_congr rfl fun J hJ => psi0_empty_ofFinset J (mem_subs2.1 hJ).2]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (subs2 C).filter (fun J => J.card = 0) = {∅} := by
    ext J
    simp only [Finset.mem_filter, mem_subs2, Finset.mem_singleton, Finset.card_eq_zero]
    constructor
    · intro h
      exact h.2
    · intro h
      subst h
      exact ⟨⟨Finset.empty_subset _, by simp⟩, rfl⟩
  rw [this, Finset.card_singleton, Nat.cast_one]

/-- `ψ̄_(1,0,0) = |𝒞|`: one singleton for each point. -/
theorem psibar_single (C : Finset R4) :
    ∑ J ∈ subs2 C, psi0 ⟨1, 0, 0⟩ (Sub2.ofFinset J) = (C.card : ℝ) := by
  rw [Finset.sum_congr rfl fun J hJ => psi0_single_ofFinset J (mem_subs2.1 hJ).2]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (subs2 C).filter (fun J => J.card = 1) = C.powersetCard 1 := by
    ext J
    simp only [Finset.mem_filter, mem_subs2, Finset.mem_powersetCard]
    constructor
    · intro h
      exact ⟨h.1.1, h.2⟩
    · intro h
      exact ⟨⟨h.1, by omega⟩, h.2⟩
  rw [this, Finset.card_powersetCard, Nat.choose_one_right]

/-! ### The added term's total -/

theorem sum_gram {ι T : Type*} [Fintype T] (I : Finset ι) (X : T → T → ℝ) (g : T → ι → ℝ) :
    ∑ i ∈ I, ∑ i' ∈ I, ∑ t, ∑ t', X t t' * (g t i * g t' i')
      = ∑ t, ∑ t', X t t' * ((∑ i ∈ I, g t i) * (∑ i' ∈ I, g t' i')) := by
  rw [sum4_comm I Finset.univ (fun i i' t t' => X t t' * (g t i * g t' i'))]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

theorem vN_dot (N : ℕ) (w : Fin 11 → ℝ) : ∑ t, vN N t * w t = -(N : ℝ) * w 0 + w 1 := by
  simp [Fin.sum_univ_succ, vN]

/-- The added terms contribute `2 (|𝒞| − N) bᵗψ̄`. -/
theorem added_total (N : ℕ) (b : Fin 11 → ℝ) (C : Finset R4) :
    ∑ J ∈ subs2 C, ∑ J' ∈ subs2 C, ∑ t, ∑ t',
        (vN N t * b t' +
            b t * vN N t') * Z 0 0 (tup0 t) (tup0 t') (Sub2.ofFinset J) (Sub2.ofFinset J')
      = 2 * ((C.card : ℝ) - N) * ∑ t, b t * ∑ J ∈ subs2 C, psi0 (tup0 t) (Sub2.ofFinset J) := by
  set pb : Fin 11 → ℝ := fun t => ∑ J ∈ subs2 C, psi0 (tup0 t) (Sub2.ofFinset J) with hpb
  have hZ : ∀ t t' J J', Z 0 0 (tup0 t) (tup0 t') J J' = psi0 (tup0 t) J * psi0 (tup0 t') J' :=
    fun t t' J J' => Z_trivial _ _ (tup0_k t) (tup0_k t') J J'
  simp only [hZ]
  rw [sum_gram (subs2 C) (fun t t' => vN N t * b t' + b t * vN N t')
    (fun t J => psi0 (tup0 t) (Sub2.ofFinset J))]
  have hv : ∑ t, vN N t * pb t = (C.card : ℝ) - N := by
    rw [vN_dot]
    have h0 : pb 0 = 1 := psibar_empty C
    have h1 : pb 1 = (C.card : ℝ) := psibar_single C
    rw [h0, h1]
    ring
  have e : ∑ t, ∑ t', (vN N t * b t' + b t * vN N t') * (pb t * pb t')
      = 2 * (∑ t, vN N t * pb t) * (∑ t, b t * pb t) := by
    simp only [add_mul, Finset.sum_add_distrib]
    have e1 : ∑ t, ∑ t', vN N t * b t' * (pb t * pb t') = (∑ t, vN N t * pb t) * (∑ t,
        b t * pb t) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
      ring
    have e2 : ∑ t, ∑ t', b t * vN N t' * (pb t * pb t') = (∑ t, vN N t * pb t) * (∑ t,
        b t * pb t) := by
      rw [Finset.sum_comm, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
      ring
    rw [e1, e2]
    ring
  show ∑ t, ∑ t', (vN N t * b t' + b t * vN N t') * (pb t * pb t') = 2 * ((C.card : ℝ) -
      N) * ∑ t, b t * pb t
  rw [e, hv]

/-! ### The theorem -/

theorem padD_quad (Dh : Matrix (Fin 10) (Fin 10) ℝ) (hD : Dh.PosSemidef) (x : Fin 11 → ℝ) :
    0 ≤ ∑ t, ∑ t', x t * padD Dh t t' * x t' := by
  have h := quad_of_psd Dh hD (fun i => x i.succ)
  simpa [Fin.sum_univ_succ, padD] using h

theorem sum_KernR_split {Λ : Type*} (S : Finset Λ) (l1 l2 : Λ → ℕ) (T : Λ → Type*)
    [∀ a, Fintype (T a)] (tup : ∀ a, T a → Tup) (F : ∀ a, Matrix (T a) (T a) ℝ) (N : ℕ)
    (Dh : Matrix (Fin 10) (Fin 10) ℝ) (b : Fin 11 → ℝ) (C : Finset R4) :
    ∑ J ∈ subs2 C, ∑ J' ∈ subs2 C, KernR S l1 l2 T tup F N Dh b (Sub2.ofFinset J) (Sub2.ofFinset J')
      = ∑ J ∈ subs2 C, ∑ J' ∈ subs2 C, Kern S l1 l2 T tup F (Sub2.ofFinset J) (Sub2.ofFinset J')
        + ∑ J ∈ subs2 C, ∑ J' ∈ subs2 C, 1 * 1 * ∑ t, ∑ t',
            padD Dh t t' * Z 0 0 (tup0 t) (tup0 t') (Sub2.ofFinset J) (Sub2.ofFinset J')
        + ∑ J ∈ subs2 C, ∑ J' ∈ subs2 C, ∑ t, ∑ t',
            (vN N t * b t' +
                b t * vN N t') * Z 0 0 (tup0 t) (tup0 t') (Sub2.ofFinset J) (Sub2.ofFinset J') := by
  simp only [KernR, replBlock, one_mul, add_mul, Finset.sum_add_distrib, add_assoc]

/-- The level-two inequality with the replaced trivial block (Section D.6, proof of
Proposition 5.7, the first display and the replacement after it): for a finite set `𝒞 ⊂ ℝ⁴` of
exactly `N` points and the kernel `K` given by positive semidefinite blocks `F a` at the labels
`a ∈ S` and by the trivial block `0 ⊕ D̂ + v_N bᵗ + b v_Nᵗ` with `D̂` positive semidefinite and `b`
arbitrary, `0 ≤ ⟨K, 𝟏𝟏ᵗ⟩ = K(∅,∅) + Σ_{S ⊆ 𝒞, 1 ≤ |S| ≤ 4} 𝒜₂K(S)`. -/
theorem prop_slices_level2_replaced {Λ : Type*} (S : Finset Λ) (l1 l2 : Λ → ℕ) (T : Λ → Type*)
    [∀ a, Fintype (T a)] (tup : ∀ a, T a → Tup) (F : ∀ a, Matrix (T a) (T a) ℝ)
    (hF : ∀ a ∈ S, (F a).PosSemidef) (N : ℕ) (Dh : Matrix (Fin 10) (Fin 10) ℝ) (hD : Dh.PosSemidef)
    (b : Fin 11 → ℝ) (C : Finset R4) (hC : C.card = N) :
    0 ≤ ∑ J ∈ subs2 C, ∑ J' ∈ subs2 C,
          KernR S l1 l2 T tup F N Dh b (Sub2.ofFinset J) (Sub2.ofFinset J')
    ∧ ∑ J ∈ subs2 C, ∑ J' ∈ subs2 C,
          KernR S l1 l2 T tup F N Dh b (Sub2.ofFinset J) (Sub2.ofFinset J')
        = KernR S l1 l2 T tup F N Dh b .empty .empty
          + ∑ Q ∈ (subs4 C).erase ∅,
              A2 (fun J J' =>
                  KernR S l1 l2 T tup F N Dh b (Sub2.ofFinset J) (Sub2.ofFinset J')) Q := by
  constructor
  · rw [sum_KernR_split, added_total, hC, sub_self, mul_zero, zero_mul, add_zero]
    refine add_nonneg (prop_slices_vcert_level2 S l1 l2 T tup F hF C).1 ?_
    exact level2_kernel_pos 0 0 tup0 (padD Dh) (padD_quad Dh hD) (subs2 C) Sub2.ofFinset (fun _ =>
        1)
  · rw [sum_subs2_eq_sum_A2
      (fun J J' => KernR S l1 l2 T tup F N Dh b (Sub2.ofFinset J) (Sub2.ofFinset J')) C]
    have hmem : (∅ : Finset R4) ∈ subs4 C := by
      rw [mem_subs4]
      exact ⟨Finset.empty_subset C, by simp⟩
    rw [← Finset.add_sum_erase (subs4 C) _ hmem, A2_empty, ofFinset_empty]

/-- The case `N = 24` of the proof of Proposition 5.7: the level-two inequality for every set of
exactly 24 points of `ℝ⁴`. -/
theorem prop_slices_level2_N24 {Λ : Type*} (S : Finset Λ) (l1 l2 : Λ → ℕ) (T : Λ → Type*)
    [∀ a, Fintype (T a)] (tup : ∀ a, T a → Tup) (F : ∀ a, Matrix (T a) (T a) ℝ)
    (hF : ∀ a ∈ S, (F a).PosSemidef) (Dh : Matrix (Fin 10) (Fin 10) ℝ) (hD : Dh.PosSemidef)
    (b : Fin 11 → ℝ) (C : Finset R4) (hC : C.card = 24) :
    0 ≤ KernR S l1 l2 T tup F 24 Dh b .empty .empty
          + ∑ Q ∈ (subs4 C).erase ∅,
              A2 (fun J J' =>
                  KernR S l1 l2 T tup F 24 Dh b (Sub2.ofFinset J) (Sub2.ofFinset J')) Q := by
  have h := prop_slices_level2_replaced S l1 l2 T tup F hF 24 Dh hD b C hC
  rw [← h.2]
  exact h.1

/-! ### `K(∅,∅) = −2N b_(0,0,0)` -/

theorem hermRe_zero_left (r m : ℕ) (g : P4) : hermRe r m 0 g = 0 := by
  simp [hermRe]

theorem Z_empty_nontriv (l1 l2 : ℕ) (h : ¬ (l1 = 0 ∧ l2 = 0)) (t t' : Tup) :
    Z l1 l2 t t' .empty .empty = 0 := by
  have hp : psi l1 l2 t .empty = 0 := by
    simp only [psi]
    rw [if_neg]
    tauto
  simp [Z, Sub2.kap, hp, hermRe_zero_left]

/-- At the empty set the kernel is `−2N b_(0,0,0)` when no label of `S` has signature `(0,0)`
(for `N = 24`: `K(∅,∅) = −48 b_1`). -/
theorem KernR_empty {Λ : Type*} (S : Finset Λ) (l1 l2 : Λ → ℕ) (T : Λ → Type*)
    [∀ a, Fintype (T a)] (tup : ∀ a, T a → Tup) (F : ∀ a, Matrix (T a) (T a) ℝ)
    (hS : ∀ a ∈ S, ¬ (l1 a = 0 ∧ l2 a = 0)) (N : ℕ) (Dh : Matrix (Fin 10) (Fin 10) ℝ)
    (b : Fin 11 → ℝ) :
    KernR S l1 l2 T tup F N Dh b .empty .empty = -2 * (N : ℝ) * b 0 := by
  have hK : Kern S l1 l2 T tup F .empty .empty = 0 := by
    unfold Kern
    refine Finset.sum_eq_zero fun a ha => ?_
    simp [Z_empty_nontriv _ _ (hS a ha)]
  have hZ : ∀ t t', Z 0 0 (tup0 t) (tup0 t') .empty .empty
      = (if t.val = 0 then 1 else 0) * (if t'.val = 0 then 1 else 0) := by
    intro t t'
    rw [Z_trivial _ _ (tup0_k t) (tup0_k t')]
    unfold tup0 psi0
    split_ifs <;> simp_all
  unfold KernR
  rw [hK, zero_add]
  simp only [hZ]
  simp [Fin.sum_univ_succ, replBlock, padD, vN]
  ring

end

end D4Packing.SlicePolynomials
