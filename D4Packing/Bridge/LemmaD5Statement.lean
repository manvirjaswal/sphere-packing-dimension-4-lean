/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Bridge.Classes
import D4Packing.Bridge.Classes18
import D4Packing.Bridge.Lagrange

/-!
# The statement of Lemma D.6

The 28 patterns and the 4 patterns at `18/100` as real matrices (`classM`, `classM18`), the summand
`dist(|x|, {0, ½})²` of Lemma D.6, and the statement of Lemma D.6 itself (`LemC26`), through
`RoundCover`.
-/

namespace D4Packing.Bridge
open Finset
noncomputable section

/-- The pattern `c` as a real matrix: entries `−½, 0, ½` off the diagonal, `1` on it. -/
def classM (c : Fin 28) : Matrix (Fin 12) (Fin 12) ℝ := Matrix.of fun i j => (class2 c i j : ℝ) / 2

theorem classM_symm (c : Fin 28) (i j : Fin 12) : classM c i j = classM c j i := by
  unfold classM
  simp only [Matrix.of_apply]
  rw [class2_symm c i j]

theorem classM_diag (c : Fin 28) (i : Fin 12) : classM c i i = 1 := by
  unfold classM
  simp only [Matrix.of_apply]
  rw [class2_diag c i]
  norm_num

/-- `dist(|x|, {0, ½})²`. -/
def dist2abs (x : ℝ) : ℝ := min (|x| ^ 2) ((|x| - 1 / 2) ^ 2)

theorem dist2abs_eq (x : ℝ) : dist2abs x = dist3sq x := by
  unfold dist2abs dist3sq
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, min_eq_right (by nlinarith : x ^ 2 ≤ (x + 1 / 2) ^ 2)]
  · have e1 : (-x) ^ 2 = x ^ 2 := by ring
    have e2 : (-x - 1 / 2) ^ 2 = (x + 1 / 2) ^ 2 := by ring
    rw [abs_of_nonpos h, e1, e2, min_comm (x ^ 2) ((x + 1 / 2) ^ 2),
      min_eq_left ((min_le_right _ _).trans (by nlinarith : x ^ 2 ≤ (x - 1 / 2) ^ 2))]

/-- The conclusion of Lemma D.6 for a family of matrices `Ls` and a bound `bd`: every 12 unit
vectors of `ℝ⁴` with `|⟨v_i, v_j⟩| ≤ 3564/4096` for `i ≠ j` and
`Σ_{i<j} dist(|⟨v_i, v_j⟩|, {0, ½})² ≤ bd` have a rounding equal, after a permutation `π` and sign
changes `η`, to one of the `Ls c`, that is, `η_i η_j ⟨v_π(i), v_π(j)⟩` lies in the cell of the entry
`(i, j)` of `Ls c` for `i ≠ j`. -/
def RoundCover {ι : Type} (Ls : ι → Matrix (Fin 12) (Fin 12) ℝ) (bd : ℝ) : Prop :=
  ∀ v : Fin 12 → E4, (∀ i, ‖v i‖ = 1) → (∀ i j, i ≠ j → |inner ℝ (v i) (v j)| ≤ 3564 / 4096) →
    (∑ i, ∑ j, if i < j then dist2abs (inner ℝ (v i) (v j)) else 0) ≤ bd →
    ∃ (c : ι) (π : Equiv.Perm (Fin 12)) (η : Fin 12 → Bool), ∀ i j, i ≠ j →
      InCell (Ls c i j) (sg (η i) * sg (η j) * inner ℝ (v (π i)) (v (π j)))

/-- The pattern `c` of the 4 patterns at `18/100` as a real matrix. -/
def classM18 (c : Fin 4) : Matrix (Fin 12) (Fin 12) ℝ :=
    Matrix.of fun i j => (class18 c i j : ℝ) / 2

/-- **Lemma D.6.** Every 12 unit vectors of `ℝ⁴` with `|⟨v_i, v_j⟩| ≤ 3564/4096` for `i ≠ j` and
`Σ_{i<j} dist(|⟨v_i, v_j⟩|, {0, ½})² ≤ 13/50` have a rounding equal, after a permutation and sign
changes, to one of the 28; if the sum is at most `18/100`, to one of 4 of them. (The 28 are the
patterns `classM` of the deposit and the 4 are `classM18`, each equal to one of the 28 after a
permutation and sign changes; the clause that one of the 28 is the Gram matrix of 12 roots, one from
each opposite pair, is not part of this statement.) -/
def LemC26 : Prop := RoundCover classM (13 / 50) ∧ RoundCover classM18 (18 / 100)

end

end D4Packing.Bridge
