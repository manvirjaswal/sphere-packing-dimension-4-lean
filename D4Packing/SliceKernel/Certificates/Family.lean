/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.SliceKernel.Certificates.Replaced

/-!
# The replaced trivial block on a weighted family

The positivity of the kernel with the replaced trivial block of the proof of Proposition 5.7
(Section D.6) on any weighted family of sets of at most two points with `v_Nᵗψ̄ = 0`
(`kernR_pos_family`), and its instance on the index sets of a code `W : Fin N → ℝ⁴`: the empty set,
the singletons `{a}` and the pairs `{a, b}` with `a < b` (`kernR_pos_code`).
-/

namespace D4Packing.SlicePolynomials
open Finset D4Packing.SliceKernel

noncomputable section

theorem sum_gram_w {ι T : Type*} [Fintype T] (I : Finset ι) (c : ι → ℝ) (X : T → T → ℝ)
    (g : T → ι → ℝ) :
    ∑ i ∈ I, ∑ i' ∈ I, c i * c i' * ∑ t, ∑ t', X t t' * (g t i * g t' i')
      = ∑ t, ∑ t', X t t' * ((∑ i ∈ I, c i * g t i) * (∑ i' ∈ I, c i' * g t' i')) := by
  have e : ∀ i i', c i * c i' * ∑ t, ∑ t', X t t' * (g t i * g t' i')
      = ∑ t, ∑ t', X t t' * ((c i * g t i) * (c i' * g t' i')) := by
    intro i i'
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    ring
  simp only [e]
  exact sum_gram I X (fun t i => c i * g t i)

/-- The positivity of the kernel with the replaced trivial block on a weighted family: if
`v_Nᵗψ̄ = 0`, that is `−N Σ_i c_i ψ_(0,0,0)(J_i) + Σ_i c_i ψ_(1,0,0)(J_i) = 0`, then
`Σ_{i,i'} c_i c_{i'} K(J_i, J_{i'}) ≥ 0` for the kernel with positive semidefinite blocks and the
replaced trivial block. -/
theorem kernR_pos_family {Λ ι : Type*} (S : Finset Λ) (l1 l2 : Λ → ℕ) (T : Λ → Type*)
    [∀ a, Fintype (T a)] (tup : ∀ a, T a → Tup) (F : ∀ a, Matrix (T a) (T a) ℝ)
    (hF : ∀ a ∈ S, (F a).PosSemidef) (N : ℕ) (Dh : Matrix (Fin 10) (Fin 10) ℝ) (hD : Dh.PosSemidef)
    (b : Fin 11 → ℝ) (I : Finset ι) (J : ι → Sub2) (c : ι → ℝ)
    (hv : ∑ t, vN N t * ∑ i ∈ I, c i * psi0 (tup0 t) (J i) = 0) :
    0 ≤ ∑ i ∈ I, ∑ i' ∈ I, c i * c i' * KernR S l1 l2 T tup F N Dh b (J i) (J i') := by
  set pb : Fin 11 → ℝ := fun t => ∑ i ∈ I, c i * psi0 (tup0 t) (J i) with hpb
  have hZ : ∀ t t' J J', Z 0 0 (tup0 t) (tup0 t') J J' = psi0 (tup0 t) J * psi0 (tup0 t') J' :=
    fun t t' J J' => Z_trivial _ _ (tup0_k t) (tup0_k t') J J'
  have split : ∀ i i', c i * c i' * KernR S l1 l2 T tup F N Dh b (J i) (J i')
      = c i * c i' * Kern S l1 l2 T tup F (J i) (J i')
        + c i * c i' * ∑ t, ∑ t', padD Dh t t' * Z 0 0 (tup0 t) (tup0 t') (J i) (J i')
        + c i * c i' * ∑ t, ∑ t', (vN N t * b t' + b t * vN N t') *
            (psi0 (tup0 t) (J i) * psi0 (tup0 t') (J i')) := by
    intro i i'
    simp only [KernR, replBlock, add_mul, Finset.sum_add_distrib, hZ]
    ring
  simp only [split, Finset.sum_add_distrib]
  have hcross : ∑ i ∈ I, ∑ i' ∈ I, c i * c i' * ∑ t, ∑ t', (vN N t * b t' + b t * vN N t') *
      (psi0 (tup0 t) (J i) * psi0 (tup0 t') (J i')) = 0 := by
    rw [sum_gram_w I c (fun t t' => vN N t * b t' + b t * vN N t') (fun t i => psi0 (tup0 t) (J i))]
    show ∑ t, ∑ t', (vN N t * b t' + b t * vN N t') * (pb t * pb t') = 0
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
    rw [e]
    have : ∑ t, vN N t * pb t = 0 := hv
    rw [this]
    ring
  rw [hcross, add_zero]
  refine add_nonneg (kern_pos S l1 l2 T tup F hF I J c) ?_
  exact level2_kernel_pos 0 0 tup0 (padD Dh) (padD_quad Dh hD) I J c

/-! ### The index family of a code -/

/-- The index sets of size at most 2 of `{0, …, n−1}`: the empty set, the singletons, and the
ordered pairs `(a, b)` (weighted `1` if `a < b` and `0` otherwise, so each pair `{a, b}` is counted
once). -/
abbrev Idx (n : ℕ) := Unit ⊕ Fin n ⊕ (Fin n × Fin n)

/-- The weight of an index set. -/
def wIdx {n : ℕ} : Idx n → ℝ
  | .inl _ => 1
  | .inr (.inl _) => 1
  | .inr (.inr p) => if p.1 < p.2 then 1 else 0

/-- The set of points of a code `W` at an index set: `∅`, `{w_a}`, `{w_a, w_b}` (listed
`w_a, w_b`). -/
def setIdx {n : ℕ} (W : Fin n → R4) : Idx n → Sub2
  | .inl _ => .empty
  | .inr (.inl a) => .single (W a)
  | .inr (.inr p) => .pair (W p.1) (W p.2)

theorem sum_Idx {n : ℕ} (f : Idx n → ℝ) :
    ∑ i, f i = f (.inl ()) + ∑ a, f (.inr (.inl a)) + ∑ a, ∑ b, f (.inr (.inr (a, b))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
  ring

theorem psibar_Idx0 {n : ℕ} (W : Fin n → R4) :
    ∑ i, wIdx i * psi0 ⟨0, 0, 0⟩ (setIdx W i) = 1 := by
  rw [sum_Idx]
  simp [wIdx, setIdx, psi0]

theorem psibar_Idx1 {n : ℕ} (W : Fin n → R4) :
    ∑ i, wIdx i * psi0 ⟨1, 0, 0⟩ (setIdx W i) = n := by
  rw [sum_Idx]
  simp [wIdx, setIdx, psi0]

theorem tup0_zero : tup0 0 = ⟨0, 0, 0⟩ := rfl
theorem tup0_one : tup0 1 = ⟨1, 0, 0⟩ := rfl

/-- The positivity on the index sets of a code of `N` points, where `v_Nᵗψ̄ = 0` holds. -/
theorem kernR_pos_code {Λ : Type*} (S : Finset Λ) (l1 l2 : Λ → ℕ) (T : Λ → Type*)
    [∀ a, Fintype (T a)] (tup : ∀ a, T a → Tup) (F : ∀ a, Matrix (T a) (T a) ℝ)
    (hF : ∀ a ∈ S, (F a).PosSemidef) (N : ℕ) (Dh : Matrix (Fin 10) (Fin 10) ℝ) (hD : Dh.PosSemidef)
    (b : Fin 11 → ℝ) (W : Fin N → R4) :
    0 ≤ ∑ i, ∑ i', wIdx i * wIdx i' * KernR S l1 l2 T tup F N Dh b (setIdx W i) (setIdx W i') := by
  refine kernR_pos_family S l1 l2 T tup F hF N Dh hD b Finset.univ (setIdx W) wIdx ?_
  rw [vN_dot, tup0_zero, tup0_one, psibar_Idx0, psibar_Idx1]
  ring

end

end D4Packing.SlicePolynomials
