/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Capture.LowRangeGeometryReal

/-!
# The roots and frames of the class B certificates

The class B certificates of Proposition 5.3 (Section D.6) order the roots as the class A identities
do (`ckIB_eq`), but at the sixteen roots `(±½, ±½, ±½, ±½)` their orthonormal rational frames are
built from `(1, 1, −1, −1)`, `(1, −1, 1, −1)` and `(1, −1, −1, 1)`; the frames are complete
(`completeB`).
-/

open scoped RealInnerProductSpace
open Finset

namespace D4Packing.Capture.Files

/-- Twice the coordinates of the roots, in the order of the class B certificates. -/
def ckIB : Fin 24 → Fin 4 → ℤ := ![![2, 0, 0, 0], ![-2, 0, 0, 0], ![0, 2, 0, 0], ![0, -2, 0, 0],
    ![0, 0, 2, 0], ![0, 0, -2, 0], ![0, 0, 0, 2], ![0, 0, 0, -2], ![1, 1, 1, 1], ![1, 1, 1, -1],
    ![1, 1, -1, 1], ![1, 1, -1, -1], ![1, -1, 1, 1], ![1, -1, 1, -1], ![1, -1, -1, 1],
    ![1, -1, -1, -1], ![-1, 1, 1, 1], ![-1, 1, 1, -1], ![-1, 1, -1, 1], ![-1, 1, -1, -1],
    ![-1, -1, 1, 1], ![-1, -1, 1, -1], ![-1, -1, -1, 1], ![-1, -1, -1, -1]]
/-- Twice the coordinates of the orthonormal frames of the tangent spaces at the roots, in the class
B certificates. -/
def frIB : Fin 24 → Fin 3 → Fin 4 → ℤ := ![![![0, 2, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 2]],
    ![![0, 2, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 2]], ![![2, 0, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 2]],
    ![![2, 0, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 2]], ![![2, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 0, 2]],
    ![![2, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 0, 2]], ![![2, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 2, 0]],
    ![![2, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 2, 0]], ![![1, 1, -1, -1], ![1, -1, 1, -1],
    ![1, -1, -1, 1]], ![![1, 1, -1, 1], ![1, -1, 1, 1], ![1, -1, -1, -1]], ![![1, 1, 1, -1],
    ![1, -1, -1, -1], ![1, -1, 1, 1]], ![![1, 1, 1, 1], ![1, -1, -1, 1], ![1, -1, 1, -1]],
    ![![1, -1, -1, -1], ![1, 1, 1, -1], ![1, 1, -1, 1]], ![![1, -1, -1, 1], ![1, 1, 1, 1],
    ![1, 1, -1, -1]], ![![1, -1, 1, -1], ![1, 1, -1, -1], ![1, 1, 1, 1]], ![![1, -1, 1, 1],
    ![1, 1, -1, 1], ![1, 1, 1, -1]], ![![-1, 1, -1, -1], ![-1, -1, 1, -1], ![-1, -1, -1, 1]],
    ![![-1, 1, -1, 1], ![-1, -1, 1, 1], ![-1, -1, -1, -1]], ![![-1, 1, 1, -1], ![-1, -1, -1, -1],
    ![-1, -1, 1, 1]], ![![-1, 1, 1, 1], ![-1, -1, -1, 1], ![-1, -1, 1, -1]], ![![-1, -1, -1, -1],
    ![-1, 1, 1, -1], ![-1, 1, -1, 1]], ![![-1, -1, -1, 1], ![-1, 1, 1, 1], ![-1, 1, -1, -1]],
    ![![-1, -1, 1, -1], ![-1, 1, -1, -1], ![-1, 1, 1, 1]],
    ![![-1, -1, 1, 1], ![-1, 1, -1, 1], ![-1, 1, 1, -1]]]

theorem ckIB_eq : ckIB = ckI := by decide

theorem complete_intB : ∀ r : Fin 24, ∀ k m : Fin 4,
    ckI r k * ckI r m +
      (frIB r 0 k * frIB r 0 m + frIB r 1 k * frIB r 1 m + frIB r 2 k * frIB r 2 m) =
      if k = m then 4 else 0 := by decide

/-- The frame vector `f_{r,a}` of the class B certificates. -/
noncomputable def FB (r : Fin 24) (a : Fin 3) : E4 := WithLp.toLp 2 (fun k => (frIB r a k : ℝ) / 2)

lemma complete_realB (r : Fin 24) (k m : Fin 4) :
    U r k * U r m + ∑ a, FB r a k * FB r a m = if k = m then 1 else 0 := by
  have h := complete_intB r k m
  simp only [U, FB, Fin.sum_univ_three, WithLp.ofLp_toLp]
  split_ifs with hkm
  · rw [if_pos hkm] at h
    have h' : ((ckI r k * ckI r m +
      (frIB r 0 k * frIB r 0 m + frIB r 1 k * frIB r 1 m + frIB r 2 k * frIB r 2 m) : ℤ) : ℝ)
      = 4 := by rw [h]; norm_num
    push_cast at h'; linarith
  · rw [if_neg hkm] at h
    have h' : ((ckI r k * ckI r m +
      (frIB r 0 k * frIB r 0 m + frIB r 1 k * frIB r 1 m + frIB r 2 k * frIB r 2 m) : ℤ) : ℝ)
      = 0 := by rw [h]; norm_num
    push_cast at h'; linarith

/-- Each class B frame completes its root to an orthonormal basis of `ℝ⁴`. -/
theorem completeB (r : Fin 24) (v : E4) :
    v = ⟪v, U r⟫ • U r + ∑ a, ⟪v, FB r a⟫ • FB r a := by
  ext m
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
      Finset.sum_apply, inner_eq]
  have : ∀ k, v k * (U r k * U r m + ∑ a, FB r a k * FB r a m) = if k = m then v m else 0 := by
    intro k; rw [complete_realB]; split_ifs with h <;> simp [h]
  have h2 : v m = ∑ k, v k * (U r k * U r m + ∑ a, FB r a k * FB r a m) := by
    rw [Finset.sum_congr rfl (fun k _ => this k), Finset.sum_ite_eq']; simp
  rw [h2, Finset.sum_mul]
  simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl; intro k _; ring
  · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; ring

end D4Packing.Capture.Files
