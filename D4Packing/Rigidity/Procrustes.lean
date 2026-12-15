/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib

/-!
# The orthogonal Procrustes step

For a real square matrix `N`, the function `Q ↦ tr(Qᵀ N)` on `O(n)` has a maximizer `Q₀`, by
compactness of `O(n)`, and at any maximizer `Q₀ᵀ N` is symmetric and positive semidefinite: compare
`Q₀` with its products with one reflection and with two. This gives the choice of `Q₀ ∈ O(4)` that
makes `Ûᵗ W` symmetric positive semidefinite in the proof of Lemma D.4 (Section D.7), and the
minimum over `O(4)` in the squared error `t_σ(W)` of Section 5.1.
-/

open Matrix Finset

namespace D4Packing.Rigidity

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The reflection in the hyperplane orthogonal to `v` (for `v ≠ 0`). -/
noncomputable def refl (v : n → ℝ) : Matrix n n ℝ := 1 - (2 / (v ⬝ᵥ v)) • vecMulVec v v

lemma refl_transpose (v : n → ℝ) : (refl v)ᵀ = refl v := by
  simp [refl, transpose_sub, transpose_smul, transpose_vecMulVec]

lemma vecMulVec_mul_vecMulVec' (a b c d : n → ℝ) :
    vecMulVec a b * vecMulVec c d = (b ⬝ᵥ c) • vecMulVec a d := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma refl_mul_self (v : n → ℝ) (hv : v ⬝ᵥ v ≠ 0) : refl v * refl v = 1 := by
  have hP := vecMulVec_mul_vecMulVec' v v v v
  have h : 2 / (v ⬝ᵥ v) * (2 / (v ⬝ᵥ v)) * (v ⬝ᵥ v) = 2 / (v ⬝ᵥ v) + 2 / (v ⬝ᵥ v) := by
    field_simp; ring
  have e : refl v * refl v = 1 - (2 / (v ⬝ᵥ v)) • vecMulVec v v - (2 / (v ⬝ᵥ v)) • vecMulVec v v
      + (2 / (v ⬝ᵥ v) * (2 / (v ⬝ᵥ v))) • (vecMulVec v v * vecMulVec v v) := by
    unfold refl
    simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        smul_sub]
    abel
  rw [e, hP, smul_smul, h, add_smul]
  abel

lemma refl_mem (v : n → ℝ) (hv : v ⬝ᵥ v ≠ 0) : refl v ∈ orthogonalGroup n ℝ := by
  rw [mem_orthogonalGroup_iff, refl_transpose]
  exact refl_mul_self v hv

lemma trace_vecMulVec_mul (a b : n → ℝ) (N : Matrix n n ℝ) :
    trace (vecMulVec a b * N) = b ⬝ᵥ (N *ᵥ a) := by
  simp only [trace, diag_apply, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma trace_refl_mul (v : n → ℝ) (N : Matrix n n ℝ) :
    trace (refl v * N) = trace N - 2 / (v ⬝ᵥ v) * (v ⬝ᵥ (N *ᵥ v)) := by
  unfold refl
  rw [sub_mul, one_mul, Matrix.smul_mul, trace_sub, trace_smul, trace_vecMulVec_mul, smul_eq_mul]

lemma trace_refl_refl_mul (v w : n → ℝ) (N : Matrix n n ℝ) :
    trace (refl w * refl v * N) = trace N - 2 / (v ⬝ᵥ v) * (v ⬝ᵥ (N *ᵥ v))
      - 2 / (w ⬝ᵥ w) * (w ⬝ᵥ (N *ᵥ w))
      + 2 / (w ⬝ᵥ w) * (2 / (v ⬝ᵥ v)) * (w ⬝ᵥ v) * (v ⬝ᵥ (N *ᵥ w)) := by
  have h : refl w * refl v * N = N - (2 / (v ⬝ᵥ v)) • (vecMulVec v v * N)
      - (2 / (w ⬝ᵥ w)) • (vecMulVec w w * N)
      + (2 / (v ⬝ᵥ v) * (2 / (w ⬝ᵥ w))) • (vecMulVec w w * vecMulVec v v * N) := by
    unfold refl
    simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        smul_sub]
    abel
  rw [h, vecMulVec_mul_vecMulVec', Matrix.smul_mul, smul_smul]
  simp only [trace_add, trace_sub, trace_smul, trace_vecMulVec_mul, smul_eq_mul]
  ring_nf

/-- If the identity maximizes `R ↦ tr(Rᵀ N)` over `O(n)`, then `N` is symmetric positive
semidefinite. -/
theorem symm_psd_of_max (N : Matrix n n ℝ)
    (h : ∀ R ∈ orthogonalGroup n ℝ, trace (Rᵀ * N) ≤ trace N) :
    Nᵀ = N ∧ ∀ v : n → ℝ, 0 ≤ v ⬝ᵥ (N *ᵥ v) := by
  have hpsd : ∀ v : n → ℝ, 0 ≤ v ⬝ᵥ (N *ᵥ v) := by
    intro v
    by_cases hv : v ⬝ᵥ v = 0
    · have : v = 0 := dotProduct_self_eq_zero.mp hv
      simp [this]
    · have h1 := h (refl v) (refl_mem v hv)
      rw [refl_transpose, trace_refl_mul] at h1
      have hpos : 0 < v ⬝ᵥ v := lt_of_le_of_ne (Finset.sum_nonneg fun i _ =>
          mul_self_nonneg (v i)) (Ne.symm hv)
      have h2 : 0 ≤ 2 / (v ⬝ᵥ v) * (v ⬝ᵥ (N *ᵥ v)) := by linarith
      have h3 : 0 < 2 / (v ⬝ᵥ v) := by positivity
      exact nonneg_of_mul_nonneg_right h2 h3
  refine ⟨?_, hpsd⟩
  have key : ∀ i j : n, i ≠ j → N i j = N j i := by
    intro i j hij
    have hji : j ≠ i := Ne.symm hij
    have ht : ∀ t : ℝ, t * (N i j - N j i) ≤ t ^ 2 * (N i i + N j j) := by
      intro t
      set v : n → ℝ := Pi.single i 1 with hvdef
      set w : n → ℝ := Pi.single i 1 + t • Pi.single j 1 with hwdef
      have hvv : v ⬝ᵥ v = 1 := by simp [hvdef]
      have hww : w ⬝ᵥ w = 1 + t ^ 2 := by
        simp [hwdef, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hij, hji]
        ring
      have hwv : w ⬝ᵥ v = 1 := by
        simp [hwdef, hvdef, add_dotProduct, smul_dotProduct, hij, hji]
      have hNv : v ⬝ᵥ (N *ᵥ v) = N i i := by
        simp [hvdef, mulVec_single_one, single_dotProduct]
      have hNvw : v ⬝ᵥ (N *ᵥ w) = N i i + t * N i j := by
        simp [hvdef, hwdef, mulVec_add, mulVec_smul, mulVec_single_one, single_dotProduct]
      have hNw : w ⬝ᵥ (N *ᵥ w) = N i i + t * N i j + t * N j i + t ^ 2 * N j j := by
        simp [hwdef, mulVec_add, mulVec_smul, mulVec_single_one, single_dotProduct, add_dotProduct,
          smul_dotProduct, dotProduct_add, dotProduct_smul]
        ring
      have hv0 : v ⬝ᵥ v ≠ 0 := by rw [hvv]; norm_num
      have hw0 : w ⬝ᵥ w ≠ 0 := by rw [hww]; positivity
      have h1 := h (refl v * refl w) (mul_mem (refl_mem v hv0) (refl_mem w hw0))
      rw [transpose_mul, refl_transpose, refl_transpose, trace_refl_refl_mul, hvv, hww, hwv, hNv,
        hNvw, hNw] at h1
      have hp : (0 : ℝ) < 1 + t ^ 2 := by positivity
      have h2 : -2 * N i i - 2 / (1 + t ^ 2) * (N i i + t * N i j + t * N j i + t ^ 2 * N j j)
          + 2 / (1 + t ^ 2) * 2 * (N i i + t * N i j) ≤ 0 := by
        have := h1
        norm_num at this
        linarith
      have h3 : (-2 * N i i - 2 / (1 + t ^ 2) * (N i i + t * N i j + t * N j i + t ^ 2 * N j j)
          + 2 / (1 + t ^ 2) * 2 * (N i i + t * N i j)) * (1 + t ^ 2)
          = 2 * (t * (N i j - N j i) - t ^ 2 * (N i i + N j j)) := by
        field_simp
        ring
      have h4 := mul_nonpos_of_nonpos_of_nonneg h2 hp.le
      rw [h3] at h4
      linarith
    set δ := N i j - N j i with hδ
    set S := N i i + N j j with hS
    have hpos : 0 < |S| + 1 := by positivity
    have h1 := ht (δ / (|S| + 1))
    have h2 : δ / (|S| + 1) * δ = δ ^ 2 / (|S| + 1) := by ring
    have h3 : (δ / (|S| + 1)) ^ 2 * S ≤ δ ^ 2 / (|S| + 1) ^ 2 * |S| := by
      rw [div_pow]
      exact mul_le_mul_of_nonneg_left (le_abs_self S) (by positivity)
    have h4 : δ ^ 2 / (|S| + 1) ≤ δ ^ 2 / (|S| + 1) ^ 2 * |S| := by
      rw [← h2]; exact le_trans h1 h3
    have h5 : δ ^ 2 * (|S| + 1) ≤ δ ^ 2 * |S| := by
      have e1 : δ ^ 2 / (|S| + 1) = δ ^ 2 * (|S| + 1) / (|S| + 1) ^ 2 := by
        field_simp
      have e2 : δ ^ 2 / (|S| + 1) ^ 2 * |S| = δ ^ 2 * |S| / (|S| + 1) ^ 2 := by ring
      rw [e1, e2] at h4
      exact (div_le_div_iff_of_pos_right (by positivity)).mp h4
    have h6 : δ ^ 2 ≤ 0 := by nlinarith
    have h7 : δ = 0 := by
      have := sq_nonneg δ
      exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h6 this)
    linarith
  ext i j
  rw [transpose_apply]
  by_cases hij : i = j
  · rw [hij]
  · exact key j i (Ne.symm hij)

theorem exists_max (N : Matrix n n ℝ) :
    ∃ Q ∈ orthogonalGroup n ℝ, ∀ R ∈ orthogonalGroup n ℝ, trace (Rᵀ * N) ≤ trace (Qᵀ * N) := by
  let S : Set (Matrix n n ℝ) := {Q | Qᵀ * Q = 1}
  have hcl : IsClosed S :=
    isClosed_eq ((continuous_id.matrix_transpose).matrix_mul continuous_id) continuous_const
  have hsub : S ⊆ Set.pi Set.univ (fun _ : n =>
      Set.pi Set.univ (fun _ : n => Set.Icc (-1 : ℝ) 1)) := by
    intro Q hQ i _ j _
    have h1 : (Qᵀ * Q) j j = 1 := by rw [show Qᵀ * Q = 1 from hQ]; simp
    rw [Matrix.mul_apply] at h1
    have h2 : Q i j * Q i j ≤ 1 := by
      rw [← h1]
      have := Finset.single_le_sum (f := fun k => Qᵀ j k * Q k j) (fun k _ => by
        rw [transpose_apply]; exact mul_self_nonneg _) (Finset.mem_univ i)
      simpa [transpose_apply] using this
    have h3 : |Q i j| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr h2
    exact abs_le.mp h3
  have hK : IsCompact (Set.pi Set.univ
      (fun _ : n => Set.pi Set.univ (fun _ : n => Set.Icc (-1 : ℝ) 1))) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hS : IsCompact S := hK.of_isClosed_subset hcl hsub
  have hne : S.Nonempty := ⟨1, by simp [S]⟩
  have hf : Continuous fun Q : Matrix n n ℝ => trace (Qᵀ * N) :=
    ((continuous_id.matrix_transpose).matrix_mul continuous_const).matrix_trace
  obtain ⟨Q, hQ, hmax⟩ := hS.exists_isMaxOn hne hf.continuousOn
  refine ⟨Q, by rw [mem_orthogonalGroup_iff']; exact hQ, fun R hR => ?_⟩
  rw [mem_orthogonalGroup_iff'] at hR
  exact hmax hR

/-- The Procrustes step: some `Q ∈ O(n)` maximizes `tr(Qᵀ N)`, and then `Qᵀ N` is symmetric
positive semidefinite. -/
theorem procrustes (N : Matrix n n ℝ) :
    ∃ Q ∈ orthogonalGroup n ℝ, (∀ R ∈ orthogonalGroup n ℝ, trace (Rᵀ * N) ≤ trace (Qᵀ * N))
      ∧ (Qᵀ * N)ᵀ = Qᵀ * N ∧ ∀ v : n → ℝ, 0 ≤ v ⬝ᵥ ((Qᵀ * N) *ᵥ v) := by
  obtain ⟨Q, hQ, hmax⟩ := exists_max N
  refine ⟨Q, hQ, hmax, ?_⟩
  apply symm_psd_of_max
  intro R hR
  have := hmax (Q * R) (mul_mem hQ hR)
  rwa [transpose_mul, Matrix.mul_assoc] at this

end D4Packing.Rigidity
