/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib
import D4Packing.Positivity.Zonal.Quat

/-!
# The projection orthogonal to a unit vector, as a traceless Hermitian matrix

For a unit vector `e` of `ℝ⁴`, `Hm e x = −i ((A e)ᴴ A x − ⟨e, x⟩)` is a traceless Hermitian `2 × 2`
matrix that represents the projection of `x` orthogonal to `e`:
`tr(Hm e x · Hm e y) = 2(⟨x, y⟩ − ⟨e, x⟩⟨e, y⟩)` (`Hm_trace_mul`). Every traceless Hermitian `2 × 2`
matrix is `V diag(l, −l) Vᴴ` with `V` unitary of determinant `1` (`special_diag`), and `pair_trace`
computes the trace of a product of two such matrices.
-/

namespace D4Packing.KernelPSD

theorem A_conjTranspose_mul_self (e : E4) (he : ‖e‖ = 1) : (A e).conjTranspose * A e = 1 := by
  have h := A_herm e e
  have hs : ((A e).conjTranspose * A e).conjTranspose = (A e).conjTranspose * A e := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hi : inner ℝ e e = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, he]
    norm_num
  rw [hs, hi] at h
  ext i j
  have hij := congrFun (congrFun h i) j
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij
  push_cast at hij
  linear_combination (1 / 2 : ℂ) * hij

theorem A_mul_conjTranspose (e : E4) (he : ‖e‖ = 1) : A e * (A e).conjTranspose = 1 :=
  mul_eq_one_comm.mp (A_conjTranspose_mul_self e he)

/-- The matrix `−i ((A e)ᴴ * A x − ⟨e, x⟩)`. -/
noncomputable def Hm (e x : E4) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-Complex.I) • ((A e).conjTranspose * A x
    - ((inner ℝ e x : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))

theorem star_negI : star (-Complex.I) = Complex.I := by
  simp

theorem star_ofReal' (t : ℝ) : star ((t : ℝ) : ℂ) = ((t : ℝ) : ℂ) := by
  simp

theorem Hm_conj (e x : E4) : (Hm e x).conjTranspose = Hm e x := by
  have h := A_herm e x
  have hg : ((A e).conjTranspose * A x).conjTranspose
      = (2 * ((inner ℝ e x : ℝ) : ℂ)) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ) - (A e).conjTranspose * A x := by
    rw [← h]
    abel
  unfold Hm
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hg, star_negI, star_ofReal']
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

theorem Hm_trace (e x : E4) : (Hm e x).trace = 0 := by
  unfold Hm
  rw [Matrix.trace_smul, Matrix.trace_sub, A_trace, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin]
  simp only [smul_eq_mul]
  push_cast
  ring

/-- The trace form: `tr(Hm e x * Hm e y) = 2(⟨x, y⟩ − ⟨e, x⟩⟨e, y⟩)` for a unit vector `e`. -/
theorem Hm_trace_mul (e x y : E4) (he : ‖e‖ = 1) :
    (Hm e x * Hm e y).trace
      = 2 * (((inner ℝ x y - inner ℝ e x * inner ℝ e y : ℝ)) : ℂ) := by
  obtain ⟨gx, hgx⟩ : ∃ gx : Matrix (Fin 2) (Fin 2) ℂ, gx = (A e).conjTranspose * A x := ⟨_, rfl⟩
  obtain ⟨gy, hgy⟩ : ∃ gy : Matrix (Fin 2) (Fin 2) ℂ, gy = (A e).conjTranspose * A y := ⟨_, rfl⟩
  have h1 : Hm e x = Complex.I • (gx.conjTranspose
      - ((inner ℝ e x : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [← Hm_conj e x]
    unfold Hm
    rw [← hgx, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, star_negI, star_ofReal']
  have h2 : Hm e y = (-Complex.I) • (gy
      - ((inner ℝ e y : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    unfold Hm
    rw [← hgy]
  have h3 : gx.conjTranspose * gy = (A x).conjTranspose * A y := by
    rw [hgx, hgy, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (A e), A_mul_conjTranspose e he, Matrix.one_mul]
  have h4 : gx.conjTranspose.trace = 2 * ((inner ℝ e x : ℝ) : ℂ) := by
    rw [Matrix.trace_conjTranspose, hgx, A_trace, star_mul', star_ofReal']
    simp
  have h5 : gy.trace = 2 * ((inner ℝ e y : ℝ) : ℂ) := by
    rw [hgy, A_trace]
  have h6 : (gx.conjTranspose * gy).trace = 2 * ((inner ℝ x y : ℝ) : ℂ) := by
    rw [h3, A_trace]
  rw [h1, h2]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, h4, h5, h6,
    Fintype.card_fin]
  push_cast
  linear_combination (-(2 * ((inner ℝ x y : ℝ) : ℂ)
    - 2 * ((inner ℝ e x : ℝ) : ℂ) * ((inner ℝ e y : ℝ) : ℂ))) * Complex.I_mul_I

/-- A traceless Hermitian 2 × 2 matrix is `V diag(l, −l) Vᴴ` with `V` unitary of determinant 1 and
`l` real. -/
theorem special_diag (H : Matrix (Fin 2) (Fin 2) ℂ) (hH : H.IsHermitian) (htr : H.trace = 0) :
    ∃ (V : Matrix (Fin 2) (Fin 2) ℂ) (l : ℝ), V.conjTranspose * V = 1 ∧ V * V.conjTranspose = 1 ∧
      V.det = 1 ∧ H = V * Matrix.diagonal ![(l : ℂ), -(l : ℂ)] * V.conjTranspose := by
  obtain ⟨U, Us, Λ, hU1, hU2, hHU, hUs, r, hr⟩ : ∃ (U Us : Matrix (Fin 2) (Fin 2) ℂ)
      (Λ : Fin 2 → ℂ),
      U * Us = 1 ∧ Us * U = 1 ∧ H = U * Matrix.diagonal Λ * Us ∧ Us = U.conjTranspose ∧
        ∃ r : Fin 2 → ℝ, Λ = fun i => ((r i : ℝ) : ℂ) := by
    refine ⟨(hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ),
      star (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ), RCLike.ofReal ∘ hH.eigenvalues,
      ?_, ?_, ?_, ?_, ?_⟩
    · exact Unitary.coe_mul_star_self _
    · exact Unitary.coe_star_mul_self _
    · exact hH.spectral_theorem
    · rfl
    · exact ⟨hH.eigenvalues, rfl⟩
  subst hUs
  subst hr
  obtain ⟨dl, hdl⟩ : ∃ dl : ℂ, dl = U.det := ⟨_, rfl⟩
  obtain ⟨dc, hdc⟩ : ∃ dc : ℂ, dc = star dl := ⟨_, rfl⟩
  have hδ : dc * dl = 1 := by
    have h := congrArg Matrix.det hU2
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one, ← hdl, ← hdc] at h
    exact h
  have hr1 : ((r 1 : ℝ) : ℂ) = -((r 0 : ℝ) : ℂ) := by
    rw [hHU, Matrix.trace_mul_cycle, hU2, Matrix.one_mul, Matrix.trace_diagonal,
      Fin.sum_univ_two] at htr
    linear_combination htr
  obtain ⟨D1, hD1⟩ : ∃ D1 : Matrix (Fin 2) (Fin 2) ℂ, D1 = Matrix.diagonal ![1, dc] := ⟨_, rfl⟩
  obtain ⟨D2, hD2⟩ : ∃ D2 : Matrix (Fin 2) (Fin 2) ℂ, D2 = Matrix.diagonal ![1, dl] := ⟨_, rfl⟩
  have hD12 : D1 * D2 = 1 := by
    rw [hD1, hD2, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    revert i
    exact Fin.forall_fin_two.mpr ⟨by simp, by simpa using hδ⟩
  have hD21 : D2 * D1 = 1 := by
    rw [hD1, hD2, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    revert i
    exact Fin.forall_fin_two.mpr ⟨by simp, by simpa [mul_comm] using hδ⟩
  have hD1c : D1.conjTranspose = D2 := by
    rw [hD1, hD2, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    revert i
    exact Fin.forall_fin_two.mpr ⟨by simp, by simp [hdc]⟩
  have hD1det : D1.det = dc := by
    rw [hD1, Matrix.det_diagonal, Fin.prod_univ_two]
    simp
  have hmid : D1 * Matrix.diagonal ![((r 0 : ℝ) : ℂ), -((r 0 : ℝ) : ℂ)] * D2
      = Matrix.diagonal (fun i => ((r i : ℝ) : ℂ)) := by
    rw [hD1, hD2, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    revert i
    refine Fin.forall_fin_two.mpr ⟨by simp, ?_⟩
    rw [hr1]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, Matrix.cons_val_fin_one]
    linear_combination (-((r 0 : ℝ) : ℂ)) * hδ
  refine ⟨U * D1, r 0, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, hD1c, Matrix.mul_assoc, ← Matrix.mul_assoc U.conjTranspose, hU2,
      Matrix.one_mul, hD21]
  · rw [Matrix.conjTranspose_mul, hD1c, Matrix.mul_assoc, ← Matrix.mul_assoc D1, hD12,
      Matrix.one_mul, hU1]
  · rw [Matrix.det_mul, hD1det, ← hdl, mul_comm, hδ]
  · rw [Matrix.conjTranspose_mul, hD1c]
    have e : U * D1 * Matrix.diagonal ![((r 0 : ℝ) : ℂ), -((r 0 : ℝ) : ℂ)] * (D2 * U.conjTranspose)
        = U * (D1 * Matrix.diagonal ![((r 0 : ℝ) : ℂ), -((r 0 : ℝ) : ℂ)] * D2) *
            U.conjTranspose := by
      simp only [Matrix.mul_assoc]
    rw [e, hmid]
    exact hHU

/-- For `V`, `V'` unitary of determinant 1 and `g = Vᴴ V'`: `g 0 0 * g 1 1 − g 1 0 * g 0 1 = 1` and
`tr(V diag(l, −l) Vᴴ · V' diag(l', −l') V'ᴴ) = 2 l l' (g 0 0 * g 1 1 + g 1 0 * g 0 1)`. -/
theorem pair_trace (V V' : Matrix (Fin 2) (Fin 2) ℂ) (l l' : ℂ)
    (hV : V.conjTranspose * V = 1) (hV' : V' * V'.conjTranspose = 1) (hd : V.det = 1)
    (hd' : V'.det = 1) (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : g = V.conjTranspose * V') :
    g 0 0 * g 1 1 - g 1 0 * g 0 1 = 1 ∧
    (V * Matrix.diagonal ![l, -l] * V.conjTranspose
        * (V' * Matrix.diagonal ![l', -l'] * V'.conjTranspose)).trace
      = 2 * l * l' * (g 0 0 * g 1 1 + g 1 0 * g 0 1) := by
  have hdet : g.det = 1 := by
    rw [hg, Matrix.det_mul, Matrix.det_conjTranspose, hd, hd', star_one, one_mul]
  have hdet2 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two, hdet]
  obtain ⟨g', hg'⟩ : ∃ g' : Matrix (Fin 2) (Fin 2) ℂ, g' = V'.conjTranspose * V := ⟨_, rfl⟩
  have hgg' : g * g' = 1 := by
    rw [hg, hg', Matrix.mul_assoc, ← Matrix.mul_assoc V', hV', Matrix.one_mul, hV]
  have hadj : g' = Matrix.adjugate g := by
    have h := congrArg (fun M => Matrix.adjugate g * M) hgg'
    simp only [Matrix.mul_one] at h
    rw [← Matrix.mul_assoc, Matrix.adjugate_mul, hdet, one_smul, Matrix.one_mul] at h
    exact h
  have he : (V * Matrix.diagonal ![l, -l] * V.conjTranspose
        * (V' * Matrix.diagonal ![l', -l'] * V'.conjTranspose)).trace
      = (Matrix.diagonal ![l, -l] * g * (Matrix.diagonal ![l', -l'] * g')).trace := by
    have e : V * Matrix.diagonal ![l, -l] * V.conjTranspose
        * (V' * Matrix.diagonal ![l', -l'] * V'.conjTranspose)
        = V * (Matrix.diagonal ![l, -l] * (V.conjTranspose * V')
          * (Matrix.diagonal ![l', -l'] * V'.conjTranspose)) := by
      simp only [Matrix.mul_assoc]
    rw [e, Matrix.trace_mul_comm, hg, hg']
    simp only [Matrix.mul_assoc]
  refine ⟨by linear_combination hdet2, ?_⟩
  rw [he, hadj, Matrix.adjugate_fin_two, Matrix.trace_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

end D4Packing.KernelPSD
