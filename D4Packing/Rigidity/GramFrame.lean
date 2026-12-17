/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Rigidity.Labeling
import D4Packing.Rigidity.GramReal

/-!
# Lemma D.4: from the Gram matrices to a frame

Lemma D.4 (`lem_gramframe`), proved as in Section D.7, and its form for a labeling
(`lem_gramframe_labeling`): a bound on the squared error `t_σ(W)` by the squared Gram error
`Γ = Σ_{i,j} (⟨w_i, w_j⟩ − ⟨u_{σ(i)}, u_{σ(j)}⟩)²`. `frob2` is the squared Frobenius norm.
-/

open Matrix Finset

namespace D4Packing.Rigidity

/-- The squared Frobenius norm of a real matrix. -/
def frob2 {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

lemma frob2_eq_trace {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frob2 A = trace (Aᵀ * A) := by
  simp only [frob2, trace, diag_apply, Matrix.mul_apply, transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma frob2_conj (V A : Matrix (Fin 4) (Fin 4) ℝ) (hV2 : V * Vᵀ = 1) :
    frob2 (Vᵀ * A * V) = frob2 A := by
  rw [frob2_eq_trace, frob2_eq_trace]
  have h : (Vᵀ * A * V)ᵀ * (Vᵀ * A * V) = Vᵀ * (Aᵀ * A) * V := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V Vᵀ, hV2, Matrix.one_mul]
  rw [h, Matrix.trace_mul_cycle, hV2, Matrix.one_mul]

lemma trace_conj (V A : Matrix (Fin 4) (Fin 4) ℝ) (hV2 : V * Vᵀ = 1) :
    trace (Vᵀ * A * V) = trace A := by
  rw [Matrix.trace_mul_cycle, hV2, Matrix.one_mul]

lemma frob2_ge_diag (A : Matrix (Fin 4) (Fin 4) ℝ) : ∑ i, A i i ^ 2 ≤ frob2 A := by
  unfold frob2
  refine Finset.sum_le_sum fun i _ => ?_
  exact Finset.single_le_sum (f := fun j => A i j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

lemma frob2_diag (m : Fin 4 → ℝ) : frob2 (diagonal m) = ∑ i, m i ^ 2 := by
  unfold frob2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [diagonal_apply_ne _ hj.symm]; ring)
    (fun h => absurd (Finset.mem_univ i) h), diagonal_apply_eq]

lemma quad_diag (V A : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 4) :
    (Vᵀ * A * V) i i = (fun a => V a i) ⬝ᵥ (A *ᵥ (fun a => V a i)) := by
  simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The spectral theorem for a real symmetric `4 × 4` matrix, in matrix form. -/
lemma spectral4 (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : Mᵀ = M) :
    ∃ (V : Matrix (Fin 4) (Fin 4) ℝ) (m : Fin 4 → ℝ),
      Vᵀ * V = 1 ∧ V * Vᵀ = 1 ∧ M = V * diagonal m * Vᵀ := by
  have hH : M.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hM
  have h1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have h2 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have h3 := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h3
  simp only [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    RCLike.ofReal_real_eq_id, Function.id_comp] at h1 h2 h3
  exact ⟨_, _, h1, h2, h3⟩

/-- The matrix core of the proof of Lemma D.4: for `M` symmetric positive semidefinite and
`G = WᵗW = M²/6 + S` with `S` positive semidefinite and `tr G = 24`, if
`Γ = ‖G‖_F² − 2‖M‖_F² + 144 ≤ 36`, then `t = 48 − 2 tr M` is at most `6 − √(36 − Γ)`. -/
lemma gram_matrix (M G : Matrix (Fin 4) (Fin 4) ℝ) (hMs : Mᵀ = M)
    (hMp : ∀ v : Fin 4 → ℝ, 0 ≤ v ⬝ᵥ (M *ᵥ v))
    (hS : ∀ v : Fin 4 → ℝ, 0 ≤ v ⬝ᵥ ((G - (1 / 6 : ℝ) • (M * M)) *ᵥ v))
    (htr : trace G = 24) (Γ : ℝ) (hΓ : Γ = frob2 G - 2 * frob2 M + 144) (h36 : Γ ≤ 36) :
    48 - 2 * trace M ≤ 6 - Real.sqrt (36 - Γ) := by
  obtain ⟨V, m, hV1, hV2, hMV⟩ := spectral4 M hMs
  have hD : Vᵀ * M * V = diagonal m := by
    rw [hMV]
    calc Vᵀ * (V * diagonal m * Vᵀ) * V = (Vᵀ * V) * diagonal m * (Vᵀ * V) := by
          simp only [Matrix.mul_assoc]
      _ = diagonal m := by rw [hV1, Matrix.one_mul, Matrix.mul_one]
  have hm : ∀ i, 0 ≤ m i := by
    intro i
    have h := hMp (fun a => V a i)
    rw [← quad_diag, hD, diagonal_apply_eq] at h
    exact h
  set S' : Matrix (Fin 4) (Fin 4) ℝ := Vᵀ * (G - (1 / 6 : ℝ) • (M * M)) * V with hS'
  have hs : ∀ i, 0 ≤ S' i i := fun i => by rw [hS', quad_diag]; exact hS _
  have hMM : Vᵀ * (M * M) * V = diagonal (fun i => m i ^ 2) := by
    have h : (Vᵀ * M * V) * (Vᵀ * M * V) = Vᵀ * (M * M) * V := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V Vᵀ, hV2, Matrix.one_mul]
    rw [← h, hD, diagonal_mul_diagonal]
    congr 1
    funext i
    ring
  have hG' : Vᵀ * G * V = (1 / 6 : ℝ) • diagonal (fun i => m i ^ 2) + S' := by
    rw [← hMM, hS', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    abel
  have hGd : ∀ i, (Vᵀ * G * V) i i = m i ^ 2 / 6 + S' i i := by
    intro i
    rw [hG', Matrix.add_apply, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul]
    ring
  have hfG : ∑ i, (m i ^ 2 / 6 + S' i i) ^ 2 ≤ frob2 G := by
    rw [← frob2_conj V G hV2]
    refine le_trans (le_of_eq ?_) (frob2_ge_diag _)
    exact Finset.sum_congr rfl fun i _ => by rw [hGd i]
  have hfM : frob2 M = ∑ i, m i ^ 2 := by
    rw [← frob2_conj V M hV2, hD, frob2_diag]
  have htM : trace M = ∑ i, m i := by
    rw [← trace_conj V M hV2, hD]
    simp [Matrix.trace]
  have htG : ∑ i, (m i ^ 2 / 6 + S' i i) = 24 := by
    rw [← htr, ← trace_conj V G hV2]
    simp only [Matrix.trace, diag_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [hGd i]
  rw [htM]
  apply gram_real m (fun i => S' i i) hm hs
  · have h6 : ∑ i : Fin 4, (6 - m i ^ 2 / 6) = 24 - ∑ i, m i ^ 2 / 6 := by
      rw [Finset.sum_sub_distrib]
      simp
      norm_num
    rw [Finset.sum_add_distrib] at htG
    rw [h6]
    linarith
  · have h : ∀ i, (6 - m i ^ 2 / 6 - S' i i) ^ 2 + 12 * S' i i
        = (m i ^ 2 / 6 + S' i i) ^ 2 - 2 * m i ^ 2 + 36 := fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hΓ, hfM]
    have h36' : ∑ _i : Fin 4, (36 : ℝ) = 144 := by simp; norm_num
    rw [h36']
    linarith
  · exact h36

/-- **Lemma D.4.** Let `W` and `Û` be `24 × 4` matrices, the rows of `W` unit vectors and those of
`Û` the roots of `D₄` in some order. If `Γ = ‖WWᵗ − ÛÛᵗ‖_F² ≤ 36`, then
`min_{Q ∈ O(4)} ‖W − ÛQ‖_F² ≤ 6 − √(36 − Γ)`. (The roots are the unit roots `u`, the order is
`σ`, and the conclusion is stated as: some `Q ∈ O(4)` has `‖W − ÛQ‖_F²` at most this.) -/
theorem lem_gramframe (W Uh : Matrix (Fin 24) (Fin 4) ℝ) (hW : ∀ i, W i ⬝ᵥ W i = 1)
    (σ : Equiv.Perm (Fin 24)) (hU : ∀ i, Uh i = u (σ i))
    (h36 : frob2 (W * Wᵀ - Uh * Uhᵀ) ≤ 36) :
    ∃ Q ∈ orthogonalGroup (Fin 4) ℝ,
      frob2 (W - Uh * Q) ≤ 6 - Real.sqrt (36 - frob2 (W * Wᵀ - Uh * Uhᵀ)) := by
  -- Ûᵗ Û = 6 I
  have hUU : Uhᵀ * Uh = (6 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext a b
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have h1 : ∑ i, Uhᵀ a i * Uh i b = ∑ i, u (σ i) a * u (σ i) b :=
      Finset.sum_congr rfl fun i _ => by rw [transpose_apply, hU i]
    rw [h1, Equiv.sum_comp σ (fun j => u j a * u j b), u_mom2]
    split_ifs <;> ring
  obtain ⟨Q, hQ, -, hsym, hpsd⟩ := procrustes (Uhᵀ * W)
  have hQ1 : Qᵀ * Q = 1 := by
    have h := hQ
    rw [mem_orthogonalGroup_iff'] at h
    exact h
  have hQ2 : Q * Qᵀ = 1 := by
    have h := hQ
    rw [mem_orthogonalGroup_iff] at h
    exact h
  refine ⟨Q, hQ, ?_⟩
  set U' : Matrix (Fin 24) (Fin 4) ℝ := Uh * Q with hU'
  set M : Matrix (Fin 4) (Fin 4) ℝ := U'ᵀ * W with hM
  have hMeq : M = Qᵀ * (Uhᵀ * W) := by rw [hM, hU', transpose_mul, Matrix.mul_assoc]
  have hMs : Mᵀ = M := by rw [hMeq]; exact hsym
  have hMp : ∀ v : Fin 4 → ℝ, 0 ≤ v ⬝ᵥ (M *ᵥ v) := by rw [hMeq]; exact hpsd
  have e1 : Wᵀ * U' = M := by rw [← hMs, hM, transpose_mul, transpose_transpose]
  have e3 : U'ᵀ * U' = (6 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    rw [hU', transpose_mul]
    calc Qᵀ * Uhᵀ * (Uh * Q) = Qᵀ * (Uhᵀ * Uh) * Q := by simp only [Matrix.mul_assoc]
      _ = (6 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
          rw [hUU, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ1]
  have e4 : U' * U'ᵀ = Uh * Uhᵀ := by
    rw [hU', transpose_mul]
    calc Uh * Q * (Qᵀ * Uhᵀ) = Uh * (Q * Qᵀ) * Uhᵀ := by simp only [Matrix.mul_assoc]
      _ = Uh * Uhᵀ := by rw [hQ2, Matrix.mul_one]
  set G : Matrix (Fin 4) (Fin 4) ℝ := Wᵀ * W with hG
  have hGs : Gᵀ = G := by rw [hG, transpose_mul, transpose_transpose]
  have htr : trace G = 24 := by
    have h : trace G = ∑ i, W i ⬝ᵥ W i := by
      simp only [hG, Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply, dotProduct]
      exact Finset.sum_comm
    rw [h, Finset.sum_congr rfl fun i _ => hW i]
    simp
  have htr6 : trace ((6 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) = 24 := by
    rw [Matrix.trace_smul, Matrix.trace_one]
    simp
    norm_num
  -- R = (I − Θ)W = W − ÛM/6, so that WᵗW = M²/6 + S with S = RᵗR
  set R : Matrix (Fin 24) (Fin 4) ℝ := W - (1 / 6 : ℝ) • (U' * M) with hR
  have hRt : Rᵀ = Wᵀ - (1 / 6 : ℝ) • (M * U'ᵀ) := by
    rw [hR, transpose_sub, transpose_smul, transpose_mul, hMs]
  have hRR : Rᵀ * R = G - (1 / 6 : ℝ) • (M * M) := by
    have h : Rᵀ * R = Wᵀ * W - (1 / 6 : ℝ) • (Wᵀ * U' * M) - (1 / 6 : ℝ) • (M * (U'ᵀ * W))
        + ((1 / 6 : ℝ) * (1 / 6)) • (M * (U'ᵀ * U') * M) := by
      rw [hRt, hR]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub,
        smul_smul, Matrix.mul_assoc]
      abel
    rw [h, e1, e3, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
    module
  have hS : ∀ v : Fin 4 → ℝ, 0 ≤ v ⬝ᵥ ((G - (1 / 6 : ℝ) • (M * M)) *ᵥ v) := by
    intro v
    rw [← hRR, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  -- the squared error is t = 48 − 2 tr M
  have hErr : frob2 (W - U') = 48 - 2 * trace M := by
    rw [frob2_eq_trace, transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, e1, e3,
      trace_sub, trace_sub, trace_sub, htr6]
    have : trace (Wᵀ * W) = 24 := htr
    rw [this]
    ring
  -- Γ = ‖M²/6 + S‖_F² − 2‖M‖_F² + 144
  have hΓ : frob2 (W * Wᵀ - Uh * Uhᵀ) = frob2 G - 2 * frob2 M + 144 := by
    rw [← e4, frob2_eq_trace, transpose_sub, transpose_mul, transpose_mul, transpose_transpose,
      transpose_transpose, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub,
      trace_sub]
    have t1 : trace (W * Wᵀ * (W * Wᵀ)) = frob2 G := by
      rw [frob2_eq_trace, hGs, hG]
      calc trace (W * Wᵀ * (W * Wᵀ)) = trace (W * (Wᵀ * (W * Wᵀ))) := by rw [Matrix.mul_assoc]
        _ = trace (Wᵀ * (W * Wᵀ) * W) := Matrix.trace_mul_comm _ _
        _ = trace (Wᵀ * W * (Wᵀ * W)) := by simp only [Matrix.mul_assoc]
    have t2 : trace (W * Wᵀ * (U' * U'ᵀ)) = frob2 M := by
      rw [frob2_eq_trace, hMs]
      calc trace (W * Wᵀ * (U' * U'ᵀ)) = trace (W * (Wᵀ * (U' * U'ᵀ))) := by rw [Matrix.mul_assoc]
        _ = trace (Wᵀ * (U' * U'ᵀ) * W) := Matrix.trace_mul_comm _ _
        _ = trace (Wᵀ * U' * (U'ᵀ * W)) := by simp only [Matrix.mul_assoc]
        _ = trace (M * M) := by rw [e1]
    have t3 : trace (U' * U'ᵀ * (W * Wᵀ)) = frob2 M := by
      rw [Matrix.trace_mul_comm, t2]
    have t4 : trace (U' * U'ᵀ * (U' * U'ᵀ)) = 144 := by
      calc trace (U' * U'ᵀ * (U' * U'ᵀ)) = trace (U' * (U'ᵀ * (U' * U'ᵀ))) := by
            rw [Matrix.mul_assoc]
        _ = trace (U'ᵀ * (U' * U'ᵀ) * U') := Matrix.trace_mul_comm _ _
        _ = trace (U'ᵀ * U' * (U'ᵀ * U')) := by simp only [Matrix.mul_assoc]
        _ = 144 := by
            rw [e3, Matrix.mul_smul, Matrix.mul_one, smul_smul, Matrix.trace_smul, Matrix.trace_one]
            simp
            norm_num
    rw [t1, t2, t3, t4]
    ring
  rw [hErr]
  exact gram_matrix M G hMs hMp hS htr _ hΓ h36

/-- Lemma D.4 for a labeling: with `Γ = Σ_{i,j} (⟨w_i, w_j⟩ − ⟨u_{σ(i)}, u_{σ(j)}⟩)²`, if `Γ ≤ 36`
then `t_σ(W) ≤ 6 − √(36 − Γ)`. -/
theorem lem_gramframe_labeling (w : Fin 24 → Fin 4 → ℝ) (σ : Equiv.Perm (Fin 24))
    (hw : ∀ i, w i ⬝ᵥ w i = 1)
    (h36 : ∑ i, ∑ j, (w i ⬝ᵥ w j - u (σ i) ⬝ᵥ u (σ j)) ^ 2 ≤ 36) :
    tsig w σ ≤ 6 - Real.sqrt (36 - ∑ i, ∑ j, (w i ⬝ᵥ w j - u (σ i) ⬝ᵥ u (σ j)) ^ 2) := by
  set W : Matrix (Fin 24) (Fin 4) ℝ := Matrix.of w with hWd
  set Uh : Matrix (Fin 24) (Fin 4) ℝ := Matrix.of (fun i => u (σ i)) with hUd
  have hΓ : frob2 (W * Wᵀ - Uh * Uhᵀ) = ∑ i, ∑ j, (w i ⬝ᵥ w j - u (σ i) ⬝ᵥ u (σ j)) ^ 2 := by
    unfold frob2
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.sub_apply, Matrix.mul_apply, transpose_apply, dotProduct, hWd, hUd,
      Matrix.of_apply]
  rw [← hΓ] at h36 ⊢
  obtain ⟨Q, hQ, hle⟩ := lem_gramframe W Uh hw σ (fun i => rfl) h36
  have hQt : Qᵀ ∈ orthogonalGroup (Fin 4) ℝ := by
    have h := hQ
    rw [mem_orthogonalGroup_iff] at h
    rw [mem_orthogonalGroup_iff']
    rw [transpose_transpose]
    exact h
  refine le_trans (tsig_le w σ Qᵀ hQt) (le_trans (le_of_eq ?_) hle)
  unfold labErr frob2
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [dotProduct, Pi.sub_apply, mulVec, transpose_apply, Matrix.sub_apply,
    Matrix.mul_apply, hWd, hUd, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : ∑ x, Q x a * u (σ i) x = ∑ x, u (σ i) x * Q x a :=
    Finset.sum_congr rfl fun x _ => mul_comm _ _
  rw [this]
  ring

end D4Packing.Rigidity
