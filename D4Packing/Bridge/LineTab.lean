/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Bridge.Lagrange

/-!
# The inequality of the line tables

The inequality from which the line tables of Section D.6 bound `E_all`: for `μ > 1` and a symmetric
`Y`, `E_all ≤ −(μ − 1) 𝒟((μL − G⁰ − Y/2)/(μ − 1)) + ‖μL − G⁰ − Y/2‖_F²/(2(μ − 1))`
`+ ½‖G⁰‖_F² − (μ/2)‖L‖_F² + μb + ½⟨Y, B⟩` over the Gram matrices `G` of rank at most 4 in the cells
of `L` with `Λ ≤ b` (`line_table_bound`), and `E_all = ½‖G − G⁰‖_F²` against a half-frame with Gram
matrix `G⁰` (`Eall_eq_half_frob`).
-/

namespace D4Packing.Bridge
open Finset
noncomputable section

variable {n : ℕ}

/-- The inequality of the line tables (Section D.6), for `n × n` matrices and rank `r`: if `G` is
positive semidefinite of rank at most `r`, `½‖G − L‖_F² ≤ b`, `Y_ij (G_ij − B_ij) ≤ 0` for all
`i, j`, `μ > 1`, and `A = (μL − G⁰ − Y/2)/(μ − 1)` is symmetric, then
`½‖G − G⁰‖_F² ≤ −(μ − 1) 𝒟(A) + ‖μL − G⁰ − Y/2‖_F²/(2(μ − 1))`
`+ ½‖G⁰‖_F² − (μ/2)‖L‖_F² + μb + ½⟨Y, B⟩`. (With `𝒟(A)` replaced by its eigenvalue lower bound
`Dlow`.) -/
theorem line_table_bound (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosSemidef) (r : ℕ) (hr : r ≤ n)
    (hrank : G.rank ≤ r) (L G0 Y B A : Matrix (Fin n) (Fin n) ℝ) (μ b : ℝ) (hμ : 1 < μ)
    (hΛ : 1 / 2 * ∑ i, ∑ j, (G i j - L i j) ^ 2 ≤ b) (hY : ∀ i j, Y i j * (G i j - B i j) ≤ 0)
    (hAe : ∀ i j, A i j = (μ * L i j - G0 i j - 1 / 2 * Y i j) / (μ - 1)) (hA : A.IsHermitian) :
    1 / 2 * ∑ i, ∑ j, (G i j - G0 i j) ^ 2
      ≤ -(μ - 1) * Dlow A hA r
        + (∑ i, ∑ j, (μ * L i j - G0 i j - 1 / 2 * Y i j) ^ 2) / (2 * (μ - 1))
        + 1 / 2 * frob G0 G0 - μ / 2 * frob L L + μ * b + 1 / 2 * frob Y B := by
  have hμ1 : 0 < μ - 1 := by linarith
  have h := dist_psd_rank_ge A hA G hG r hr hrank
  have e : ∀ i j, 1 / 2 * (G i j - G0 i j) ^ 2
      = -(μ - 1) / 2 * (A i j - G i j) ^ 2
        + (μ * L i j - G0 i j - 1 / 2 * Y i j) ^ 2 / (2 * (μ - 1))
        + 1 / 2 * (G0 i j * G0 i j) - μ / 2 * (L i j * L i j) + μ * (1 / 2 * (G i j - L i j) ^ 2)
        + 1 / 2 * (Y i j * G i j) := by
    intro i j
    rw [hAe]
    field_simp
    ring
  have hsum : 1 / 2 * ∑ i, ∑ j, (G i j - G0 i j) ^ 2
      = -(μ - 1) / 2 * ∑ i, ∑ j, (A i j - G i j) ^ 2
        + (∑ i, ∑ j, (μ * L i j - G0 i j - 1 / 2 * Y i j) ^ 2) / (2 * (μ - 1))
        + 1 / 2 * frob G0 G0 - μ / 2 * frob L L + μ * (1 / 2 * ∑ i, ∑ j, (G i j - L i j) ^ 2)
        + 1 / 2 * frob Y G := by
    unfold frob
    simp only [Finset.mul_sum, Finset.sum_div]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have := e i j
    linarith
  have hYG : frob Y G ≤ frob Y B := by
    unfold frob
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have := hY i j
    linarith
  have h1 : -(μ - 1) / 2 * ∑ i, ∑ j, (A i j - G i j) ^ 2 ≤ -(μ - 1) * Dlow A hA r := by
    unfold Dlow
    nlinarith
  have h2 : μ * (1 / 2 * ∑ i, ∑ j, (G i j - L i j) ^ 2) ≤ μ * b :=
    mul_le_mul_of_nonneg_left hΛ (by linarith)
  rw [hsum]
  linarith

/-- The choice of `B` on a cell in (D.5): if `lo ≤ x ≤ hi` and `B` is `hi` when `Y ≥ 0` and `lo`
otherwise, then `Y (x − B) ≤ 0`. -/
theorem cell_end {Y x lo hi : ℝ} (h1 : lo ≤ x) (h2 : x ≤ hi) :
    Y * (x - if 0 ≤ Y then hi else lo) ≤ 0 := by
  split_ifs with h
  · exact mul_nonpos_of_nonneg_of_nonpos h (by linarith)
  · exact mul_nonpos_of_nonpos_of_nonneg (not_le.mp h).le (by linarith)

/-- `E_all` against a half-frame is `½‖G − G⁰‖_F²`, with `G` the Gram matrix of the vectors and `G⁰`
that of the half-frame. -/
theorem Eall_eq_half_frob (V : Fin 12 → E4) (hV : ∀ k, ‖V k‖ = 1) (ρ : Fin 12 → Fin 24) :
    Eall V ρ = 1 / 2 * ∑ i, ∑ j, (gramM V i j - gramM (fun k => root (ρ k)) i j) ^ 2 := by
  have h := sum_sum_eq_two_lt (fun i j => (gramM V i j - gramM (fun k => root (ρ k)) i j) ^ 2)
    (fun i j => by
      simp only [gramM, Matrix.of_apply]
      rw [real_inner_comm (V i) (V j), real_inner_comm (root (ρ i)) (root (ρ j))])
  have hd : ∑ i, (gramM V i i - gramM (fun k => root (ρ k)) i i) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [gramM, Matrix.of_apply]
    rw [inner_self_of_unit (hV i), inner_self_of_unit (norm_root _)]
    ring
  unfold Eall
  rw [h, hd]
  simp only [gramM, Matrix.of_apply]
  ring

end

end D4Packing.Bridge
