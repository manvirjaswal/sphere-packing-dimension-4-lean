/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Rigidity.Near24

/-!
# Theorem 5.1 with a rotation

Section 5.1 notes that the reflection in a coordinate hyperplane carries the roots to themselves,
so that the minimum over `O(4)` in `t_σ(W)` equals the minimum over rotations, the labeling being
changed accordingly (`exists_rotation`, `dsq_le_iff_rotation`). With it Theorem 5.1 is stated with
a rotation `Q`, a matrix of `O(4)` of determinant `1`: the bound `(27ε)²` (`thm_near24_rotation`)
and the statement at cap `1/2` (`cap_half_rotation`), with Propositions 5.2 and 5.3 as hypotheses.
-/

open Matrix Finset

namespace D4Packing.Rigidity

/-! ### The reflection `x₁ ↦ −x₁` on the roots -/

/-- The index of the image of the root `u_i` under the reflection `x₁ ↦ −x₁`. -/
def reflIdx (i : Fin 24) : Fin 24 :=
  ⟨if i.val < 2 then 1 - i.val else if i.val < 8 then i.val else 31 - i.val, by
    have := i.isLt; split_ifs <;> omega⟩

theorem U2_refl : ∀ (i : Fin 24) (a : Fin 4),
    U2 (reflIdx i) a = if a = 0 then -U2 i a else U2 i a := by decide +kernel

theorem reflIdx_invol : ∀ i : Fin 24, reflIdx (reflIdx i) = i := by decide +kernel

/-- The matrix of the reflection `x₁ ↦ −x₁`. -/
noncomputable def reflMat : Matrix (Fin 4) (Fin 4) ℝ :=
  diagonal fun a => if a = 0 then -1 else 1

theorem reflMat_mulVec_u (i : Fin 24) : reflMat *ᵥ u i = u (reflIdx i) := by
  funext a
  rw [reflMat, mulVec_diagonal]
  simp only [u, U2_refl]
  by_cases ha : a = 0
  · rw [ite_eq_left ha, ite_eq_left ha]; push_cast; ring
  · rw [ite_eq_right ha, ite_eq_right ha]; ring

theorem reflMat_mem : reflMat ∈ orthogonalGroup (Fin 4) ℝ := by
  have h : (fun a : Fin 4 => (if a = 0 then (-1 : ℝ) else 1) * (if a = 0 then (-1 : ℝ) else 1))
      = fun _ => 1 := by
    funext a
    by_cases ha : a = 0 <;> simp [ha]
  rw [mem_orthogonalGroup_iff, reflMat, diagonal_transpose, diagonal_mul_diagonal, h,
    diagonal_one]

theorem reflMat_det : reflMat.det = -1 := by
  rw [reflMat, det_diagonal, Fin.prod_univ_four, ite_eq_left rfl,
    ite_eq_right (by decide : ¬ (1 : Fin 4) = 0), ite_eq_right (by decide : ¬ (2 : Fin 4) = 0),
    ite_eq_right (by decide : ¬ (3 : Fin 4) = 0)]
  norm_num

/-! ### From an orthogonal matrix to a rotation -/

/-- The remark of Section 5.1 that the minimum over `O(4)` equals the minimum over rotations, the
labeling being changed accordingly: for a labeling `σ` and `Q ∈ O(4)` there are a labeling `σ'`
and a rotation `Q'` with `Q' u_{σ'(i)} = Q u_{σ(i)}` for every `i`. -/
theorem exists_rotation (σ : Equiv.Perm (Fin 24)) (Q : Matrix (Fin 4) (Fin 4) ℝ)
    (hQ : Q ∈ orthogonalGroup (Fin 4) ℝ) :
    ∃ σ' : Equiv.Perm (Fin 24), ∃ Q' ∈ orthogonalGroup (Fin 4) ℝ,
      Q'.det = 1 ∧ ∀ i, Q' *ᵥ u (σ' i) = Q *ᵥ u (σ i) := by
  have hdet : Q.det * Q.det = 1 := by
    have h := hQ
    rw [mem_orthogonalGroup_iff] at h
    have h2 := congrArg Matrix.det h
    rwa [det_mul, det_transpose, det_one] at h2
  rcases mul_self_eq_one_iff.mp hdet with h1 | h1
  · exact ⟨σ, Q, hQ, h1, fun _ => rfl⟩
  · refine ⟨σ.trans ⟨reflIdx, reflIdx, reflIdx_invol, reflIdx_invol⟩, Q * reflMat,
      mul_mem hQ reflMat_mem, ?_, fun i => ?_⟩
    · rw [det_mul, h1, reflMat_det]
      norm_num
    · rw [← mulVec_mulVec, reflMat_mulVec_u]
      show Q *ᵥ u (reflIdx (reflIdx (σ i))) = Q *ᵥ u (σ i)
      rw [reflIdx_invol]

/-- `d(W)² ≤ c` exactly when some labeling and some rotation have squared error at most `c`. -/
theorem dsq_le_iff_rotation (w : Fin 24 → Fin 4 → ℝ) (c : ℝ) :
    dsq w ≤ c ↔ ∃ σ, ∃ Q ∈ orthogonalGroup (Fin 4) ℝ, Q.det = 1 ∧ labErr w σ Q ≤ c := by
  rw [dsq_le_iff]
  constructor
  · rintro ⟨σ, Q, hQ, h⟩
    obtain ⟨σ', Q', hQ', hd, he⟩ := exists_rotation σ Q hQ
    have hE : labErr w σ' Q' = labErr w σ Q := by
      unfold labErr
      exact Finset.sum_congr rfl fun i _ => by rw [he i]
    exact ⟨σ', Q', hQ', hd, hE.le.trans h⟩
  · rintro ⟨σ, Q, hQ, -, h⟩
    exact ⟨σ, Q, hQ, h⟩

/-! ### Theorem 5.1 -/

/-- **Theorem 5.1.** Let `0 ≤ ε ≤ 3/2000`, and let `w_1, …, w_24` be unit vectors of `ℝ⁴` with
`⟨w_i, w_j⟩ ≤ 1/2 + ε` for `i ≠ j`. Then there are a rotation `Q` and a bijection `σ` of
`{1, …, 24}` with `Σ_i |w_i − Q u_{σ(i)}|² ≤ (27ε)²`, where `u_1, …, u_24` are the roots of `D₄`
scaled to norm `1`. (Propositions 5.2 and 5.3 are the hypotheses `h52` and `h53`; the sum is
`labErr w σ Q`.) -/
theorem thm_near24_rotation (h52 : ThmK5015) (h53 : PropCapture) (ε : ℝ)
    (w : Fin 24 → Fin 4 → ℝ) (hε0 : 0 ≤ ε) (hε : ε ≤ 3 / 2000) (hw : ∀ i, w i ⬝ᵥ w i = 1)
    (hx : ∀ i j, i ≠ j → w i ⬝ᵥ w j ≤ 1 / 2 + ε) :
    ∃ σ : Equiv.Perm (Fin 24), ∃ Q ∈ orthogonalGroup (Fin 4) ℝ,
      Q.det = 1 ∧ labErr w σ Q ≤ (27 * ε) ^ 2 := by
  obtain ⟨σ, Q, hQ, h⟩ := thm_near24_matrix (thm_near24 h52 h53) ε w hε0 hε hw hx
  exact (dsq_le_iff_rotation w _).mp ((dsq_le_iff w _).mpr ⟨σ, Q, hQ, h⟩)

/-- **Theorem 5.1**, last statement: any `24` unit vectors of `ℝ⁴` with pairwise inner products at
most `1/2` are, in some order, a rotated copy of `u_1, …, u_24`. (Propositions 5.2 and 5.3 are the
hypotheses `h52` and `h53`, and `σ` is the order.) -/
theorem cap_half_rotation (h52 : ThmK5015) (h53 : PropCapture) (w : Fin 24 → Fin 4 → ℝ)
    (hw : ∀ i, w i ⬝ᵥ w i = 1) (hx : ∀ i j, i ≠ j → w i ⬝ᵥ w j ≤ 1 / 2) :
    ∃ σ : Equiv.Perm (Fin 24), ∃ Q ∈ orthogonalGroup (Fin 4) ℝ,
      Q.det = 1 ∧ ∀ i, w i = Q *ᵥ u (σ i) := by
  obtain ⟨σ, Q, hQ, hd, h⟩ := thm_near24_rotation h52 h53 0 w le_rfl (by norm_num) hw
    (fun i j hij => (hx i j hij).trans (by norm_num))
  have hzero : labErr w σ Q = 0 :=
    le_antisymm (h.trans (by norm_num)) (labErr_nonneg w σ Q)
  refine ⟨σ, Q, hQ, hd, fun i => ?_⟩
  unfold labErr at hzero
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => dot_self_nonneg _)).mp
    hzero i (Finset.mem_univ i)
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hi)

end D4Packing.Rigidity
