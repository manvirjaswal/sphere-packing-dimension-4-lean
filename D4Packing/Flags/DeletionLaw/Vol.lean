/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.DeletionLaw.Schur

/-!
# The deletion step of Lemma 2.7

For a face `T` with `ℓ` sites put `Wt T = 2^(ℓ−1) N_s det M`; for a simplex this is
`((ℓ − 1)! vol T)²`, and the volume itself is not used. The step
`wᵢ √Wt(T) = √(s − sᵢ) √Wt(T ∖ vᵢ)`, with `wᵢ = zᵢ/N_s` and `sᵢ` the squared circumradius of
`T ∖ {vᵢ}`, is the step of the proof of Lemma 2.7: the pyramid over the facet opposite `vᵢ` has
as height the distance `√(s − sᵢ)` between the two circumcenters and occupies the fraction
`zᵢ/N_s` of the volume of the face. For a single site `Wt = 1`, and for an edge `Wt = 4s`.
-/

namespace D4Packing.CellBounds.DeletionLaw

open Matrix Finset Real

/-- `Wt T = 2^(ℓ−1) N_s det M` for a family `T` of `ℓ` sites. -/
noncomputable def Wt {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → V4) : ℝ :=
  2 ^ (Fintype.card ι - 1) * (Nval (sOf v) * (Mmat v).det)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem Wt_pos {v : ι → V4} (hS : ∃ q s, Face v q s) : 0 < Wt v := by
  obtain ⟨q, hF⟩ := sOf_spec hS
  unfold Wt
  have h1 := Nval_pos hF.lt2
  have h2 := (M_posDef hF).det_pos
  positivity

omit [DecidableEq ι] in
/-- Deleting a site of a face with at least two sites leaves a face. -/
theorem face_del' {v : ι → V4} (hS : ∃ q s, Face v q s) (h2 : 2 ≤ Fintype.card ι) (i : ι) :
    ∃ q s, Face (del v i) q s := by
  obtain ⟨q, s, hF⟩ := hS
  have : Nonempty {j // j ≠ i} := by
    obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i
    exact ⟨⟨j, hj⟩⟩
  obtain ⟨q', s', -, hF'⟩ := face_del hF i
  exact ⟨q', s', hF'⟩

theorem wOf_nonneg {v : ι → V4} (hS : ∃ q s, Face v q s) (i : ι) : 0 ≤ wOf v i := by
  obtain ⟨q, hF⟩ := sOf_spec hS
  exact div_nonneg (by linarith [z_ge_one hF i]) (Nval_pos hF.lt2).le

theorem wOf_sum {v : ι → V4} (hS : ∃ q s, Face v q s) : ∑ i, wOf v i = 1 := by
  obtain ⟨q, hF⟩ := sOf_spec hS
  unfold wOf
  rw [← sum_div, sum_z hF]
  exact div_self (Nval_pos hF.lt2).ne'

/-- The step of Lemma 2.7, squared: `wᵢ² Wt(T) = (s − sᵢ) Wt(T ∖ vᵢ)`. -/
theorem w_sq {v : ι → V4} (hS : ∃ q s, Face v q s) (h2 : 2 ≤ Fintype.card ι) (i : ι) :
    wOf v i ^ 2 * Wt v = (sOf v - sOf (del v i)) * Wt (del v i) := by
  obtain ⟨q, hF⟩ := sOf_spec hS
  obtain ⟨q', hF'⟩ := sOf_spec (face_del' hS h2 i)
  have hst := step_sq hF i hF'
  have ha : 0 < 2 - sOf v := by linarith [hF.lt2]
  have hb : 0 < 2 - sOf (del v i) := by linarith [hF'.lt2]
  have hc : Fintype.card {j // j ≠ i} - 1 = Fintype.card ι - 2 := by rw [card_del]; omega
  have hp : (2 : ℝ) ^ (Fintype.card ι - 1) = 2 * 2 ^ (Fintype.card ι - 2) := by
    rw [← pow_succ']; congr 1; omega
  unfold Wt wOf
  rw [hc, hp]
  unfold Nval at hst ⊢
  have e1 : (zvec v i / (2 / (2 - sOf v))) ^ 2 *
      (2 * 2 ^ (Fintype.card ι - 2) * (2 / (2 - sOf v) * (Mmat v).det)) =
      (2 - sOf v) * 2 ^ (Fintype.card ι - 2) * (zvec v i ^ 2 * (Mmat v).det) := by
    field_simp
  rw [e1, hst]
  field_simp
  ring

/-- The step of Lemma 2.7: `wᵢ √Wt(T) = √(s − sᵢ) √Wt(T ∖ vᵢ)`. -/
theorem w_step {v : ι → V4} (hS : ∃ q s, Face v q s) (h2 : 2 ≤ Fintype.card ι) (i : ι) :
    wOf v i * √(Wt v) = √(sOf v - sOf (del v i)) * √(Wt (del v i)) := by
  have hW' := (Wt_pos (face_del' hS h2 i)).le
  rw [← Real.sqrt_mul' _ hW', ← w_sq hS h2 i, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (wOf_nonneg hS i)]

theorem Mmat_subsingleton {κ : Type*} [Fintype κ] [DecidableEq κ] [Subsingleton κ] (u : κ → V4) :
    Mmat u = 1 := by
  ext a b
  obtain rfl := Subsingleton.elim a b
  rw [Mmat_apply, D0_diag]
  simp

/-- A single site: `Wt = 1` and `s = 0`. -/
theorem Wt_point {κ : Type*} [Fintype κ] [DecidableEq κ] (u : κ → V4) (hS : ∃ q s, Face u q s)
    (h1 : Fintype.card κ = 1) : Wt u = 1 ∧ sOf u = 0 := by
  have : Subsingleton κ := Fintype.card_le_one_iff_subsingleton.mp h1.le
  obtain ⟨q, hF⟩ := sOf_spec hS
  have hM := Mmat_subsingleton u
  have hz : zvec u = fun _ => 1 := by
    unfold zvec; rw [hM]; simp
  have hN : Nval (sOf u) = 1 := by
    rw [← sum_z hF, hz]; simp [h1]
  have hs : sOf u = 0 := by
    unfold Nval at hN
    have h2 : 0 < 2 - sOf u := by linarith [hF.lt2]
    rw [div_eq_one_iff_eq h2.ne'] at hN
    linarith
  refine ⟨?_, hs⟩
  unfold Wt
  rw [hN, hM, h1]
  simp

/-- An edge: `Wt = 4s`, its squared length, `s` being the squared half-length. -/
theorem Wt_edge {v : ι → V4} (hS : ∃ q s,
    Face v q s) (h2 : Fintype.card ι = 2) : Wt v = 4 * sOf v := by
  have hsq : ∀ i, wOf v i ^ 2 * Wt v = sOf v := by
    intro i
    have h := w_sq hS h2.ge i
    obtain ⟨hW, hs⟩ := Wt_point (del v i) (face_del' hS h2.ge i) (by rw [card_del, h2])
    rw [hW, hs] at h
    linarith
  have hWp := Wt_pos hS
  obtain ⟨x, y, hxy, huniv⟩ := Finset.card_eq_two.mp
    (by rw [Finset.card_univ]; exact h2 : (univ : Finset ι).card = 2)
  have hsum : wOf v x + wOf v y = 1 := by
    have h := wOf_sum hS
    rwa [huniv, sum_pair hxy] at h
  have h2sq : wOf v x ^ 2 = wOf v y ^ 2 :=
    mul_right_cancel₀ hWp.ne' ((hsq x).trans (hsq y).symm)
  have heq : wOf v x = wOf v y := by
    linear_combination h2sq - (wOf v x - wOf v y) * hsum
  have hx : wOf v x = 1 / 2 := by linarith
  have h := hsq x
  rw [hx] at h
  linarith

theorem sqrt_Wt_edge {v : ι → V4} (hS : ∃ q s, Face v q s) (h2 : Fintype.card ι = 2) :
    √(Wt v) = 2 * √(sOf v) := by
  rw [Wt_edge hS h2, Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

theorem sOf_edge_pos {v : ι → V4} (hS : ∃ q s,
    Face v q s) (h2 : Fintype.card ι = 2) : 0 < sOf v := by
  have := Wt_pos hS
  rw [Wt_edge hS h2] at this
  linarith

end D4Packing.CellBounds.DeletionLaw
