/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib
import D4Packing.Marked.TwoClass.Kernels
import D4Packing.Counts.Defs

/-!
# The zonal functions and the bilinear form of a matrix

The functions `Z_k = U_k/(k + 1)` (`Zk`), the statement `MatZonalPSD` of Lemma 4.1 (a) with a
positive semidefinite matrix (proved in `Final.lean`), and the bilinear form `vᵗ M w` written as a
double sum (`qf`), with its algebra and the Cauchy–Schwarz inequality for a positive semidefinite
`M`; used by the radial bound of Section E.5.
-/

namespace D4Packing.Radial
open Finset Matrix D4Packing.PackingBounds

/-- `Z_k = U_k/(k + 1)`, the zonal harmonic of degree `k` on `S³` normalized by `Z_k(1) = 1`, with
`U_k` the Chebyshev polynomial of the second kind `D4Packing.TwoClass.Uk`. -/
noncomputable def Zk (k : ℕ) (x : ℝ) : ℝ := D4Packing.TwoClass.Uk k x / ((k : ℝ) + 1)

theorem Uk_one_aux (k : ℕ) :
    D4Packing.TwoClass.Uk k 1 = (k : ℝ) + 1 ∧ D4Packing.TwoClass.Uk (k + 1) 1 = (k : ℝ) + 2 := by
  induction k with
  | zero => norm_num [D4Packing.TwoClass.Uk]
  | succ k ih =>
    refine ⟨by rw [ih.2]; push_cast; ring, ?_⟩
    show 2 * 1 * D4Packing.TwoClass.Uk (k + 1) 1 - D4Packing.TwoClass.Uk k 1 = _
    rw [ih.1, ih.2]; push_cast; ring

theorem Uk_one (k : ℕ) : D4Packing.TwoClass.Uk k 1 = (k : ℝ) + 1 := (Uk_one_aux k).1

theorem Zk_one (k : ℕ) : Zk k 1 = 1 := by
  unfold Zk; rw [Uk_one]; have : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- The statement of Lemma 4.1 (a): for every positive semidefinite matrix `Q`, every finite family
of unit vectors `x_i` of `ℝ⁴`, every family of vectors `p_i` of the size of `Q`, and every `k ≥ 1`,
`Σ_{i,j} p_iᵗ Q p_j Z_k(⟨x_i, x_j⟩) ≥ 0`, the sum running over all ordered pairs, `i = j` included.
It is proved as `matZonalPSD` in `Final.lean`. -/
def MatZonalPSD : Prop :=
  ∀ (m : Type) [Fintype m] (ι : Type) [Fintype ι] (Q : Matrix m m ℝ), Q.PosSemidef →
    ∀ (x : ι → E4) (p : ι → m → ℝ) (k : ℕ), 1 ≤ k → (∀ i, ‖x i‖ = 1) →
      0 ≤ ∑ i, ∑ j, (p i ⬝ᵥ (Q *ᵥ p j)) * Zk k (inner ℝ (x i) (x j))

/-! ## The bilinear form of a matrix, written as a double sum -/

/-- The bilinear form `qf M v w = vᵗ M w`, written as a double sum. -/
def qf {m : Type} [Fintype m] (M : Matrix m m ℝ) (v w : m → ℝ) : ℝ := ∑ i, ∑ j, v i * M i j * w j

set_option linter.unusedSectionVars false
variable {m : Type} [Fintype m]

theorem dot_mulVec_eq_qf (M : Matrix m m ℝ) (v w : m → ℝ) : v ⬝ᵥ (M *ᵥ w) = qf M v w := by
  simp only [qf, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem qf_add_left (M : Matrix m m ℝ) (v v' w : m → ℝ) :
    qf M (v + v') w = qf M v w + qf M v' w := by
  simp only [qf, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem qf_add_right (M : Matrix m m ℝ) (v w w' : m → ℝ) :
    qf M v (w + w') = qf M v w + qf M v w' := by
  simp only [qf, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem qf_sum_left {ι : Type} (s : Finset ι) (M : Matrix m m ℝ) (v : ι → m → ℝ) (w : m → ℝ) :
    qf M (∑ a ∈ s, v a) w = ∑ a ∈ s, qf M (v a) w := by
  simp only [qf, Finset.sum_apply, Finset.sum_mul]
  exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm

theorem qf_sum_right {ι : Type} (s : Finset ι) (M : Matrix m m ℝ) (v : m → ℝ) (w : ι → m → ℝ) :
    qf M v (∑ a ∈ s, w a) = ∑ a ∈ s, qf M v (w a) := by
  simp only [qf, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
  exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm

theorem PosSemidef.symm_apply {M : Matrix m m ℝ} (hM : M.PosSemidef) (i j : m) : M j i = M i j := by
  have h := hM.1.apply i j
  simpa using h

theorem qf_comm {M : Matrix m m ℝ} (hM : M.PosSemidef) (v w : m → ℝ) : qf M v w = qf M w v := by
  unfold qf
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [PosSemidef.symm_apply hM j i]; ring

theorem qf_nonneg {M : Matrix m m ℝ} (hM : M.PosSemidef) (v : m → ℝ) : 0 ≤ qf M v v := by
  have h := hM.dotProduct_mulVec_nonneg v
  rw [star_trivial, dot_mulVec_eq_qf] at h
  exact h

end D4Packing.Radial
