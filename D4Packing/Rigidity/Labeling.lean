/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Rigidity.ContactCore
import D4Packing.Rigidity.Procrustes

/-!
# Codes and labelings

Section 5.1: the squared error `t_σ(W)` of a labeling, the labeling distance `d(W)`, and the fact
that both minima are attained. A list of 24 vectors `W` is a family `w : Fin 24 → Fin 4 → ℝ`, the
roots are `u i` for `i : Fin 24`, and a labeling is a permutation `σ` of `Fin 24`.
-/

open Matrix Finset

namespace D4Packing.Rigidity

/-- The squared error `Σ_i |w_i − Q u_{σ(i)}|²` of the labeling `σ` and the matrix `Q`. -/
noncomputable def labErr (w : Fin 24 → Fin 4 → ℝ) (σ : Equiv.Perm (Fin 24))
    (Q : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ i, (w i - Q *ᵥ u (σ i)) ⬝ᵥ (w i - Q *ᵥ u (σ i))

/-- The squared error of a labeling, `t_σ(W) = min_{Q ∈ O(4)} Σ_i |w_i − Q u_{σ(i)}|²`. -/
noncomputable def tsig (w : Fin 24 → Fin 4 → ℝ) (σ : Equiv.Perm (Fin 24)) : ℝ :=
  ⨅ Q : orthogonalGroup (Fin 4) ℝ, labErr w σ Q.1

/-- The squared labeling distance, `d(W)² = min_σ t_σ(W)`. -/
noncomputable def dsq (w : Fin 24 → Fin 4 → ℝ) : ℝ := ⨅ σ : Equiv.Perm (Fin 24), tsig w σ

/-- The labeling distance `d(W) = min_σ t_σ(W)^{1/2}`. -/
noncomputable def labDist (w : Fin 24 → Fin 4 → ℝ) : ℝ := Real.sqrt (dsq w)

lemma mulVec_dot (Q : Matrix (Fin 4) (Fin 4) ℝ) (x y : Fin 4 → ℝ) :
    (Q *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Qᵀ *ᵥ y) := by
  simp only [mulVec, dotProduct, transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma orth_dot (Q : Matrix (Fin 4) (Fin 4) ℝ) (hQ : Q ∈ orthogonalGroup (Fin 4) ℝ)
    (x y : Fin 4 → ℝ) : (Q *ᵥ x) ⬝ᵥ (Q *ᵥ y) = x ⬝ᵥ y := by
  have h := hQ
  rw [mem_orthogonalGroup_iff'] at h
  rw [mulVec_dot, mulVec_mulVec, h, one_mulVec]

lemma orthT_dot (Q : Matrix (Fin 4) (Fin 4) ℝ) (hQ : Q ∈ orthogonalGroup (Fin 4) ℝ)
    (x y : Fin 4 → ℝ) : (Qᵀ *ᵥ x) ⬝ᵥ (Qᵀ *ᵥ y) = x ⬝ᵥ y := by
  have h := hQ
  rw [mem_orthogonalGroup_iff] at h
  rw [mulVec_dot, transpose_transpose, mulVec_mulVec, h, one_mulVec]

/-- The matrix `Σ_i w_i u_{σ(i)}ᵗ`; `tr(Qᵗ N)` is the cross term of the squared error. -/
noncomputable def Nmat (w : Fin 24 → Fin 4 → ℝ) (σ : Equiv.Perm (Fin 24)) :
    Matrix (Fin 4) (Fin 4) ℝ := fun a b => ∑ i, w i a * u (σ i) b

lemma sum_comm3 {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ] (f : ι → κ → μ → ℝ) :
    ∑ i, ∑ a, ∑ b, f i a b = ∑ b, ∑ a, ∑ i, f i a b := by
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

lemma sum_dot_eq_trace (w : Fin 24 → Fin 4 → ℝ) (σ : Equiv.Perm (Fin 24))
    (Q : Matrix (Fin 4) (Fin 4) ℝ) :
    ∑ i, w i ⬝ᵥ (Q *ᵥ u (σ i)) = trace (Qᵀ * Nmat w σ) := by
  have hL : ∑ i, w i ⬝ᵥ (Q *ᵥ u (σ i)) = ∑ i, ∑ a, ∑ b, Q a b * (w i a * u (σ i) b) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hR : trace (Qᵀ * Nmat w σ) = ∑ b, ∑ a, ∑ i, Q a b * (w i a * u (σ i) b) := by
    simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, Nmat, Finset.mul_sum]
  rw [hL, hR, sum_comm3]

lemma labErr_eq (w : Fin 24 → Fin 4 → ℝ) (σ : Equiv.Perm (Fin 24))
    (Q : Matrix (Fin 4) (Fin 4) ℝ) (hQ : Q ∈ orthogonalGroup (Fin 4) ℝ) :
    labErr w σ Q = ∑ i, w i ⬝ᵥ w i + 24 - 2 * trace (Qᵀ * Nmat w σ) := by
  rw [← sum_dot_eq_trace]
  unfold labErr
  have h : ∀ i, (w i - Q *ᵥ u (σ i)) ⬝ᵥ (w i - Q *ᵥ u (σ i))
      = w i ⬝ᵥ w i + 1 - 2 * (w i ⬝ᵥ (Q *ᵥ u (σ i))) := by
    intro i
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, orth_dot Q hQ, u_unit,
      dotProduct_comm (Q *ᵥ u (σ i)) (w i)]
    ring
  have h24 : ∑ _i : Fin 24, (1 : ℝ) = 24 := by simp
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, h24]

lemma labErr_nonneg (w : Fin 24 → Fin 4 → ℝ) (σ : Equiv.Perm (Fin 24))
    (Q : Matrix (Fin 4) (Fin 4) ℝ) : 0 ≤ labErr w σ Q :=
  Finset.sum_nonneg fun _ _ => dot_self_nonneg _

lemma labErr_bdd (w : Fin 24 → Fin 4 → ℝ) (σ : Equiv.Perm (Fin 24)) :
    BddBelow (Set.range fun Q : orthogonalGroup (Fin 4) ℝ => labErr w σ Q.1) :=
  ⟨0, by rintro _ ⟨R, rfl⟩; exact labErr_nonneg w σ R.1⟩

lemma tsig_le (w : Fin 24 → Fin 4 → ℝ) (σ : Equiv.Perm (Fin 24))
    (Q : Matrix (Fin 4) (Fin 4) ℝ) (hQ : Q ∈ orthogonalGroup (Fin 4) ℝ) :
    tsig w σ ≤ labErr w σ Q :=
  ciInf_le (labErr_bdd w σ) (⟨Q, hQ⟩ : orthogonalGroup (Fin 4) ℝ)

/-- The minimum over `O(4)` in `t_σ(W)` is attained, and at a minimizer `Q` the matrix
`Qᵗ Σ_i w_i u_{σ(i)}ᵗ` is symmetric: the displacement is orthogonal to the infinitesimal
rotations, the first-order condition used in the proof of Lemma 5.4. -/
lemma exists_best (w : Fin 24 → Fin 4 → ℝ) (σ : Equiv.Perm (Fin 24)) :
    ∃ Q ∈ orthogonalGroup (Fin 4) ℝ, tsig w σ = labErr w σ Q
      ∧ (Qᵀ * Nmat w σ)ᵀ = Qᵀ * Nmat w σ := by
  obtain ⟨Q, hQ, hmax, hsym, -⟩ := procrustes (Nmat w σ)
  refine ⟨Q, hQ, ?_, hsym⟩
  apply le_antisymm
  · exact tsig_le w σ Q hQ
  · have : Nonempty (orthogonalGroup (Fin 4) ℝ) := ⟨⟨Q, hQ⟩⟩
    apply le_ciInf
    intro R
    rw [labErr_eq w σ Q hQ, labErr_eq w σ R.1 R.2]
    linarith [hmax R.1 R.2]

lemma tsig_nonneg (w : Fin 24 → Fin 4 → ℝ) (σ : Equiv.Perm (Fin 24)) : 0 ≤ tsig w σ := by
  obtain ⟨Q, -, h, -⟩ := exists_best w σ
  rw [h]
  exact labErr_nonneg w σ Q

lemma dsq_nonneg (w : Fin 24 → Fin 4 → ℝ) : 0 ≤ dsq w :=
  Real.iInf_nonneg fun σ => tsig_nonneg w σ

/-- The minimum over labelings is attained. -/
lemma exists_label (w : Fin 24 → Fin 4 → ℝ) : ∃ σ, dsq w = tsig w σ := by
  obtain ⟨σ, h⟩ := exists_eq_ciInf_of_finite (f := fun σ : Equiv.Perm (Fin 24) => tsig w σ)
  exact ⟨σ, h.symm⟩

lemma dsq_le (w : Fin 24 → Fin 4 → ℝ) (σ : Equiv.Perm (Fin 24)) : dsq w ≤ tsig w σ :=
  ciInf_le (Set.finite_range _).bddBelow σ

/-- `d(W)² ≤ c` exactly when some labeling and some `Q ∈ O(4)` have squared error at most `c`. -/
lemma dsq_le_iff (w : Fin 24 → Fin 4 → ℝ) (c : ℝ) :
    dsq w ≤ c ↔ ∃ σ, ∃ Q ∈ orthogonalGroup (Fin 4) ℝ, labErr w σ Q ≤ c := by
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := exists_label w
    obtain ⟨Q, hQ, hb, -⟩ := exists_best w σ
    exact ⟨σ, Q, hQ, by rw [← hb, ← hσ]; exact h⟩
  · rintro ⟨σ, Q, hQ, h⟩
    exact le_trans (dsq_le w σ) (le_trans (tsig_le w σ Q hQ) h)

end D4Packing.Rigidity
