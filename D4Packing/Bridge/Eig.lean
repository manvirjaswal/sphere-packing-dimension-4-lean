/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib

/-!
# The eigenvalue bound for `𝒟`, for operators

The lower bound in the formula for `𝒟` of Section D.4, method (ii), for a symmetric operator `T` on
a finite-dimensional real inner product space: if `T` has eigenvalues `μ_0 ≥ … ≥ μ_{n−1}`, `G` is
positive semidefinite with kernel of dimension at least `n − r`, and `ν_0 ≥ … ≥ ν_{n−1}` are the
eigenvalues of `T − G`, then `Σ_{l<r} min{μ_l, 0}² + Σ_{l≥r} μ_l² ≤ Σ_l ν_l²` (`sum_sq_eig_ge`).
Mathlib has the spectral theorem with sorted eigenvalues but no min-max principle, so the two
comparisons it needs, `ν_l ≤ μ_l` and `μ_{l+r} ≤ ν_l`, are proved here by intersecting subspaces.
-/

namespace D4Packing.Bridge
open Finset Module
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ} {T S : E →ₗ[ℝ] E}

theorem apply_eb (hT : T.IsSymmetric) (hn : finrank ℝ E = n) (i : Fin n) :
    T (hT.eigenvectorBasis hn i) = hT.eigenvalues hn i • hT.eigenvectorBasis hn i := by
  have := hT.apply_eigenvectorBasis hn i
  simpa using this

theorem inner_apply_eq_sum (hT : T.IsSymmetric) (hn : finrank ℝ E = n) (x : E) :
    inner ℝ (T x) x
      = ∑ i, hT.eigenvalues hn i * (inner ℝ (hT.eigenvectorBasis hn i) x) ^ 2 := by
  rw [← (hT.eigenvectorBasis hn).sum_inner_mul_inner (T x) x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hT x (hT.eigenvectorBasis hn i), apply_eb hT hn i, real_inner_smul_right,
    real_inner_comm (hT.eigenvectorBasis hn i) x]
  ring

theorem norm_sq_eq_sum (hT : T.IsSymmetric) (hn : finrank ℝ E = n) (x : E) :
    ‖x‖ ^ 2 = ∑ i, (inner ℝ (hT.eigenvectorBasis hn i) x) ^ 2 := by
  have h := (hT.eigenvectorBasis hn).sum_inner_mul_inner x x
  rw [real_inner_self_eq_norm_sq] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (hT.eigenvectorBasis hn i) x]
  ring

/-- The span of the eigenvectors with indices in `I`. -/
def eigSpan (hT : T.IsSymmetric) (hn : finrank ℝ E = n) (I : Finset (Fin n)) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range fun j : I => hT.eigenvectorBasis hn j)

theorem finrank_eigSpan (hT : T.IsSymmetric) (hn : finrank ℝ E = n) (I : Finset (Fin n)) :
    finrank ℝ (eigSpan hT hn I) = I.card := by
  unfold eigSpan
  rw [finrank_span_eq_card, Fintype.card_coe]
  exact ((hT.eigenvectorBasis hn).orthonormal.comp _ Subtype.val_injective).linearIndependent

theorem eigSpan_coord (hT : T.IsSymmetric) (hn : finrank ℝ E = n) (I : Finset (Fin n)) {x : E}
    (hx : x ∈ eigSpan hT hn I) {i : Fin n} (hi : i ∉ I) :
    inner ℝ (hT.eigenvectorBasis hn i) x = 0 := by
  unfold eigSpan at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    exact (hT.eigenvectorBasis hn).orthonormal.2 (fun e => hi (e ▸ j.2))
  | zero => simp
  | add y z _ _ hy hz => rw [inner_add_right, hy, hz, add_zero]
  | smul c y _ hy => rw [real_inner_smul_right, hy, mul_zero]

/-- The half of the min-max principle used here: if `⟨Tx, x⟩ ≥ t‖x‖²` on a subspace of dimension
more than `k`, then `μ_k ≥ t`. -/
theorem le_eigenvalue_of_subspace (hT : T.IsSymmetric) (hn : finrank ℝ E = n) (V : Submodule ℝ E)
    (k : Fin n) (t : ℝ) (hV : (k : ℕ) < finrank ℝ V)
    (hq : ∀ x ∈ V, t * ‖x‖ ^ 2 ≤ inner ℝ (T x) x) : t ≤ hT.eigenvalues hn k := by
  have hU := finrank_eigSpan hT hn (Finset.Ici k)
  rw [Fin.card_Ici] at hU
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq V (eigSpan hT hn (Finset.Ici k))
  have hle := Submodule.finrank_le (V ⊔ eigSpan hT hn (Finset.Ici k))
  have hk := k.2
  have hpos : 1 ≤ finrank ℝ ↥(V ⊓ eigSpan hT hn (Finset.Ici k)) := by omega
  obtain ⟨x, hx, hx0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp hpos)
  have hc : ∀ i : Fin n, i < k → inner ℝ (hT.eigenvectorBasis hn i) x = 0 := fun i hi =>
    eigSpan_coord hT hn (Finset.Ici k) hx.2 (fun h => absurd (Finset.mem_Ici.mp h) (not_le.mpr hi))
  have hnorm : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx0) 2
  have h1 := hq x hx.1
  rw [inner_apply_eq_sum hT hn] at h1
  have h2 : ∑ i, hT.eigenvalues hn i * (inner ℝ (hT.eigenvectorBasis hn i) x) ^ 2
      ≤ hT.eigenvalues hn k * ‖x‖ ^ 2 := by
    rw [norm_sq_eq_sum hT hn, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i < k
    · rw [hc i hi]; simp
    · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hn (not_lt.mp hi)) (sq_nonneg _)
  exact le_of_mul_le_mul_right (h1.trans h2) hnorm

theorem eigSpan_Iic_rayleigh (hT : T.IsSymmetric) (hn : finrank ℝ E = n) (l : Fin n) {x : E}
    (hx : x ∈ eigSpan hT hn (Finset.Iic l)) : hT.eigenvalues hn l * ‖x‖ ^ 2 ≤ inner ℝ (T x) x := by
  rw [inner_apply_eq_sum hT hn, norm_sq_eq_sum hT hn, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i ≤ l
  · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hn hi) (sq_nonneg _)
  · rw [eigSpan_coord hT hn (Finset.Iic l) hx (fun h => hi (Finset.mem_Iic.mp h))]; simp

/-- Monotonicity of the sorted eigenvalues: if `⟨Sx, x⟩ ≤ ⟨Tx, x⟩` for all `x`, then `ν_l ≤ μ_l`. -/
theorem eig_mono (hS : S.IsSymmetric) (hT : T.IsSymmetric) (hn : finrank ℝ E = n)
    (h : ∀ x, inner ℝ (S x) x ≤ inner ℝ (T x) x) (l : Fin n) :
    hS.eigenvalues hn l ≤ hT.eigenvalues hn l := by
  refine le_eigenvalue_of_subspace hT hn (eigSpan hS hn (Finset.Iic l)) l _ ?_ ?_
  · rw [finrank_eigSpan, Fin.card_Iic]; omega
  · intro x hx
    exact (eigSpan_Iic_rayleigh hS hn l hx).trans (h x)

/-- Interlacing: if `⟨Tx, x⟩ ≤ ⟨Sx, x⟩` on a subspace of codimension at most `r`, then
`μ_{l+r} ≤ ν_l`. -/
theorem eig_interlace (hS : S.IsSymmetric) (hT : T.IsSymmetric) (hn : finrank ℝ E = n)
    (K : Submodule ℝ E) (r : ℕ) (hK : n ≤ finrank ℝ K + r)
    (h : ∀ x ∈ K, inner ℝ (T x) x ≤ inner ℝ (S x) x) (l m : Fin n) (hlm : (m : ℕ) = l + r) :
    hT.eigenvalues hn m ≤ hS.eigenvalues hn l := by
  refine le_eigenvalue_of_subspace hS hn (eigSpan hT hn (Finset.Iic m) ⊓ K) l _ ?_ ?_
  · have h1 := finrank_eigSpan hT hn (Finset.Iic m)
    rw [Fin.card_Iic] at h1
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (eigSpan hT hn (Finset.Iic m)) K
    have h3 := Submodule.finrank_le (eigSpan hT hn (Finset.Iic m) ⊔ K)
    omega
  · intro x hx
    exact (eigSpan_Iic_rayleigh hT hn m hx.1).trans (h x hx.2)

/-- The sorted eigenvalues as a sequence, `0` from the index `n` on. -/
def eigN (hT : T.IsSymmetric) (hn : finrank ℝ E = n) (i : ℕ) : ℝ :=
  if h : i < n then hT.eigenvalues hn ⟨i, h⟩ else 0

theorem sq_eq_min_max (x : ℝ) : x ^ 2 = (min x 0) ^ 2 + (max x 0) ^ 2 := by
  rcases le_total x 0 with h | h
  · rw [min_eq_left h, max_eq_right h]; ring
  · rw [min_eq_right h, max_eq_left h]; ring

/-- The counting step of `sum_sq_eig_ge`, for sequences. -/
theorem seq_bound (μ ν : ℕ → ℝ) (n r : ℕ) (hr : r ≤ n) (h1 : ∀ l, l < n → ν l ≤ μ l)
    (h2 : ∀ l, l + r < n → μ (l + r) ≤ ν l) (h3 : ∀ l, l + r < n → μ (l + r) ≤ μ l) :
    ∑ l ∈ Finset.range r, (min (μ l) 0) ^ 2 + ∑ l ∈ Finset.Ico r n, (μ l) ^ 2
      ≤ ∑ l ∈ Finset.range n, (ν l) ^ 2 := by
  have hpt : ∀ l ∈ Finset.range n,
      (min (μ l) 0) ^ 2 + (if l + r < n then (max (μ (l + r)) 0) ^ 2 else 0) ≤ (ν l) ^ 2 := by
    intro l hl
    have hl' := Finset.mem_range.mp hl
    have a1 := h1 l hl'
    by_cases hc : l + r < n
    · rw [if_pos hc]
      have a2 := h2 l hc
      have a3 := h3 l hc
      rcases le_or_gt (μ (l + r)) 0 with h0 | h0
      · rw [max_eq_right h0]
        rcases le_total (μ l) 0 with hm | hm
        · rw [min_eq_left hm]; nlinarith
        · rw [min_eq_right hm]; nlinarith [sq_nonneg (ν l)]
      · rw [max_eq_left h0.le, min_eq_right (h0.le.trans a3)]
        nlinarith
    · rw [if_neg hc]
      rcases le_total (μ l) 0 with hm | hm
      · rw [min_eq_left hm]; nlinarith
      · rw [min_eq_right hm]; nlinarith [sq_nonneg (ν l)]
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib] at hsum
  have ea : ∑ l ∈ Finset.range n, (if l + r < n then (max (μ (l + r)) 0) ^ 2 else 0)
      = ∑ j ∈ Finset.Ico r n, (max (μ j) 0) ^ 2 := by
    rw [← Finset.sum_filter, Finset.sum_Ico_eq_sum_range]
    have hf : (Finset.range n).filter (fun l => l + r < n) = Finset.range (n - r) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hf]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [add_comm]
  have eb : ∑ l ∈ Finset.range n, (min (μ l) 0) ^ 2
      = ∑ l ∈ Finset.range r, (min (μ l) 0) ^ 2 + ∑ l ∈ Finset.Ico r n, (min (μ l) 0) ^ 2 :=
    (Finset.sum_range_add_sum_Ico (fun l => (min (μ l) 0) ^ 2) hr).symm
  have ec : ∑ l ∈ Finset.Ico r n, (μ l) ^ 2
      = ∑ l ∈ Finset.Ico r n, (min (μ l) 0) ^ 2 + ∑ l ∈ Finset.Ico r n, (max (μ l) 0) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => sq_eq_min_max (μ l)
  rw [ea, eb] at hsum
  rw [ec]
  linarith

/-- The eigenvalue bound for `𝒟` for operators (Section D.4, method (ii)): if `T` is symmetric with
sorted eigenvalues `μ`, `G` has `⟨Gx, x⟩ ≥ 0` and kernel of dimension at least `n − r`, and
`S = T − G` is symmetric with sorted eigenvalues `ν`, then
`Σ_{l<r} min{μ_l, 0}² + Σ_{r≤l<n} μ_l² ≤ Σ_{l<n} ν_l²`. -/
theorem sum_sq_eig_ge (hT : T.IsSymmetric) (hS : S.IsSymmetric) (hn : finrank ℝ E = n)
    (G : E →ₗ[ℝ] E) (hG : ∀ x, 0 ≤ inner ℝ (G x) x) (hTS : ∀ x, S x = T x - G x)
    (r : ℕ) (hr : r ≤ n)
    (hK : n ≤ finrank ℝ (LinearMap.ker G) + r) :
    ∑ l ∈ Finset.range r, (min (eigN hT hn l) 0) ^ 2 + ∑ l ∈ Finset.Ico r n, (eigN hT hn l) ^ 2
      ≤ ∑ l ∈ Finset.range n, (eigN hS hn l) ^ 2 := by
  refine seq_bound (eigN hT hn) (eigN hS hn) n r hr ?_ ?_ ?_
  · intro l hl
    unfold eigN
    rw [dif_pos hl, dif_pos hl]
    refine eig_mono hS hT hn (fun x => ?_) ⟨l, hl⟩
    rw [hTS x, inner_sub_left]
    linarith [hG x]
  · intro l hl
    have hl' : l < n := by omega
    unfold eigN
    rw [dif_pos hl, dif_pos hl']
    refine eig_interlace hS hT hn (LinearMap.ker G) r hK (fun x hx => ?_) ⟨l, hl'⟩ ⟨l + r, hl⟩ rfl
    rw [hTS x, LinearMap.mem_ker.mp hx, sub_zero]
  · intro l hl
    have hl' : l < n := by omega
    unfold eigN
    rw [dif_pos hl, dif_pos hl']
    exact hT.eigenvalues_antitone hn (Fin.mk_le_mk.mpr (Nat.le_add_right l r))

end

end D4Packing.Bridge
