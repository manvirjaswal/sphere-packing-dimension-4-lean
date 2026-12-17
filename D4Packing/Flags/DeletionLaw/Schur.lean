/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cells.Flags.Defs

/-!
# The Schur complement identity behind Lemma 2.7

For a face `v` with matrix `M = I − Δ`, `z = M⁻¹1` and `N_s = Σ zᵢ` (Lemma 2.6), and the face
`del v i` with the site `vᵢ` deleted, whose matrix `M'` is a principal submatrix of `M`, with
`z' = M'⁻¹1` and `N_{s'} = Σ z'`: put `τ = 1 + γᵗz'`, with `γ` the removed column of `Δ`. Then
`zᵢ det M = τ det M'`, by Cramer's rule and the block determinant (`z_det`), and
`N_s − N_{s'} = zᵢ τ` (`N_diff`), hence `zᵢ² det M = (N_s − N_{s'}) det M'` (`step_sq`).
-/

namespace D4Packing.CellBounds.DeletionLaw

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Cramer's rule for `z = M⁻¹1`: `zᵢ det M` is the determinant of `M` with column `i` replaced
by `1`. -/
theorem z_cramer {v : ι → V4} {q : V4} {s : ℝ} (hF : Face v q s) (i : ι) :
    zvec v i * (Mmat v).det = ((Mmat v).updateCol i (fun _ => 1)).det := by
  have hdet : IsUnit (Mmat v).det := (isUnit_iff_isUnit_det _).mp (M_posDef hF).isUnit
  have h := congrFun (det_smul_inv_mulVec_eq_cramer (Mmat v) (fun _ => (1 : ℝ)) hdet) i
  rw [cramer_apply] at h
  rw [← h]
  simp only [zvec, Pi.smul_apply, smul_eq_mul]
  ring

/-- The block determinant: `M` with column `i` replaced by `1` has determinant `τ det M'`. -/
theorem det_updateCol_one {v : ι → V4} (i : ι) {q' : V4} {s' : ℝ} (hF' : Face (del v i) q' s') :
    ((Mmat v).updateCol i (fun _ => 1)).det =
      (1 + ∑ k : {j // j ≠ i}, zvec (del v i) k * D0 v k i) * (Mmat (del v i)).det := by
  set N : Matrix ι ι ℝ := (Mmat v).updateCol i (fun _ => 1) with hN
  rw [det_toBlock N (fun j => j ≠ i)]
  have hA : N.toBlock (fun j => j ≠ i) (fun j => j ≠ i) = Mmat (del v i) := by
    ext a b
    rw [toBlock_apply, hN, updateCol_apply, ite_eq_right b.2, Mmat_del]
  rw [hA]
  have : Invertible (Mmat (del v i)) := (M_posDef hF').isUnit.invertible
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv, mul_comm]
  congr 1
  have : Unique {j // ¬ (j ≠ i)} :=
    ⟨⟨⟨i, fun h => h rfl⟩⟩, fun a => Subtype.ext (not_not.mp a.2)⟩
  rw [det_unique]
  have hd : ((default : {j // ¬ (j ≠ i)}) : ι) = i := not_not.mp (default : {j // ¬ (j ≠ i)}).2
  rw [Matrix.sub_apply, Matrix.mul_assoc, Matrix.mul_apply]
  have h1 : N.toBlock (fun j => ¬ (j ≠ i)) (fun j => ¬ (j ≠ i)) default default = 1 := by
    rw [toBlock_apply, hN, updateCol_apply, ite_eq_left hd]
  have h2 : ∀ l : {j // j ≠ i},
      N.toBlock (fun j => ¬ (j ≠ i)) (fun j => j ≠ i) default l *
        ((Mmat (del v i))⁻¹ * N.toBlock (fun j => j ≠ i) (fun j => ¬ (j ≠ i))) l default =
      -(zvec (del v i) l * D0 v l i) := by
    intro l
    have e1 : N.toBlock (fun j => ¬ (j ≠ i)) (fun j => j ≠ i) default l = -D0 v l i := by
      rw [toBlock_apply, hN, updateCol_apply, ite_eq_right l.2, hd, Mmat_apply, ite_eq_right (Ne.symm l.2),
        D0_symm' v i l]
      ring
    have e2 : ((Mmat (del v i))⁻¹ * N.toBlock (fun j => j ≠ i) (fun j => ¬ (j ≠ i))) l default =
        zvec (del v i) l := by
      rw [Matrix.mul_apply]
      simp only [zvec, mulVec, dotProduct]
      apply sum_congr rfl
      intro k _
      rw [toBlock_apply, hN, updateCol_apply, ite_eq_left hd]
    rw [e1, e2]; ring
  rw [h1, sum_congr rfl (fun l _ => h2 l), sum_neg_distrib]
  ring

/-- `zᵢ det M = τ det M'`, with `τ = 1 + γᵗz'`. -/
theorem z_det {v : ι → V4} {q : V4} {s : ℝ} (hF : Face v q s) (i : ι) {q' : V4} {s' : ℝ}
    (hF' : Face (del v i) q' s') :
    zvec v i * (Mmat v).det =
      (1 + ∑ k : {j // j ≠ i}, zvec (del v i) k * D0 v k i) * (Mmat (del v i)).det := by
  rw [z_cramer hF i, det_updateCol_one i hF']

/-- `N_s − N_{s'} = zᵢ τ`. -/
theorem N_diff {v : ι → V4} {q : V4} {s : ℝ} (hF : Face v q s) (i : ι) {q' : V4} {s' : ℝ}
    (hF' : Face (del v i) q' s') :
    Nval s - Nval s' = zvec v i * (1 + ∑ k : {j // j ≠ i}, zvec (del v i) k * D0 v k i) := by
  have h1 := sum_z hF
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i, sum_restrict hF i hF', sum_z hF'] at h1
  linear_combination -h1

/-- The Schur complement identity `zᵢ² det M = (N_s − N_{s'}) det M'`. -/
theorem step_sq {v : ι → V4} {q : V4} {s : ℝ} (hF : Face v q s) (i : ι) {q' : V4} {s' : ℝ}
    (hF' : Face (del v i) q' s') :
    zvec v i ^ 2 * (Mmat v).det = (Nval s - Nval s') * (Mmat (del v i)).det := by
  rw [N_diff hF i hF']
  linear_combination zvec v i * z_det hF i hF'

end D4Packing.CellBounds.DeletionLaw
