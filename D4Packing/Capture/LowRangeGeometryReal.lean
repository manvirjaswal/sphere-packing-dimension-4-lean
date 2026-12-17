/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Capture.LowRangeGeometry

/-!
# The roots, frames and normalizing maps of the class A identities in `ℝ⁴`

The roots `u_r` and frame vectors `f_{r,a}` of the class A identities as vectors of `ℝ⁴`, with the
completeness `v = ⟨v, u_r⟩u_r + Σ_a ⟨v, f_{r,a}⟩ f_{r,a}`, and the maps `g_r` as elements of `O(4)`
with `g_r u_s = u_{ρ_r s}`.
-/

open scoped RealInnerProductSpace
open Finset

namespace D4Packing.Capture.Files

/-- The root `u_r`, in the order of the class A identities. -/
noncomputable def U (r : Fin 24) : E4 := WithLp.toLp 2 (fun k => (ckI r k : ℝ) / 2)

/-- The frame vector `f_{r,a}` of the tangent space at `u_r`. -/
noncomputable def F (r : Fin 24) (a : Fin 3) : E4 := WithLp.toLp 2 (fun k => (frI r a k : ℝ) / 2)

lemma inner_eq (v w : E4) : ⟪v, w⟫ = ∑ k, v k * w k := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]

lemma complete_real (r : Fin 24) (k m : Fin 4) :
    U r k * U r m + ∑ a, F r a k * F r a m = if k = m then 1 else 0 := by
  have h := complete_int r k m
  simp only [U, F, Fin.sum_univ_three, WithLp.ofLp_toLp]
  split_ifs with hkm
  · rw [ite_eq_left hkm] at h
    have h' : ((ckI r k * ckI r m +
      (frI r 0 k * frI r 0 m + frI r 1 k * frI r 1 m + frI r 2 k * frI r 2 m) : ℤ) : ℝ)
      = 4 := by rw [h]; norm_num
    push_cast at h'; linarith
  · rw [ite_eq_right hkm] at h
    have h' : ((ckI r k * ckI r m +
      (frI r 0 k * frI r 0 m + frI r 1 k * frI r 1 m + frI r 2 k * frI r 2 m) : ℤ) : ℝ)
      = 0 := by rw [h]; norm_num
    push_cast at h'; linarith

theorem complete (r : Fin 24) (v : E4) :
    v = ⟪v, U r⟫ • U r + ∑ a, ⟪v, F r a⟫ • F r a := by
  ext m
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
      Finset.sum_apply, inner_eq]
  have : ∀ k, v k * (U r k * U r m + ∑ a, F r a k * F r a m) = if k = m then v m else 0 := by
    intro k; rw [complete_real]; split_ifs with h <;> simp [h]
  have h2 : v m = ∑ k, v k * (U r k * U r m + ∑ a, F r a k * F r a m) := by
    rw [Finset.sum_congr rfl (fun k _ => this k), Finset.sum_ite_eq']; simp
  rw [h2, Finset.sum_mul]
  simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl; intro k _; ring
  · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; ring

lemma U_inner (i j : Fin 24) : ⟪U i, U j⟫ = ((∑ k, ckI i k * ckI j k : ℤ) : ℝ) / 4 := by
  rw [inner_eq]; simp only [U, PiLp.toLp_apply]; push_cast; rw [Finset.sum_div]
  apply Finset.sum_congr rfl; intro k _; ring

theorem norm_int : ∀ r : Fin 24, ∑ k, ckI r k * ckI r k = 4 := by decide

lemma U_inner_self (r : Fin 24) : ⟪U r, U r⟫ = 1 := by rw [U_inner, norm_int]; norm_num

lemma U_norm (r : Fin 24) : ‖U r‖ = 1 := by
  have h := U_inner_self r
  rw [real_inner_self_eq_norm_sq] at h
  have := norm_nonneg (U r); nlinarith

/-- The map `g_r` as a linear map of `ℝ⁴`. -/
noncomputable def gLin (r : Fin 24) : E4 →ₗ[ℝ] E4 where
  toFun v := WithLp.toLp 2 (fun k => ∑ m, ((gI r k m : ℝ) / 2) * v m)
  map_add' v w := by ext k; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by ext k; simp [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring

lemma g_orth_real (r : Fin 24) (i j : Fin 4) :
    ∑ a, ((gI r a i : ℝ) / 2) * ((gI r a j : ℝ) / 2) = if i = j then 1 else 0 := by
  have h := g_orth r i j
  simp only [Fin.sum_univ_four]
  split_ifs with hij
  · rw [ite_eq_left hij] at h
    have h' : ((gI r 0 i * gI r 0 j + gI r 1 i * gI r 1 j + gI r 2 i * gI r 2 j +
      gI r 3 i * gI r 3 j : ℤ) : ℝ)
      = 4 := by rw [h]; norm_num
    push_cast at h'; linarith
  · rw [ite_eq_right hij] at h
    have h' : ((gI r 0 i * gI r 0 j + gI r 1 i * gI r 1 j + gI r 2 i * gI r 2 j +
      gI r 3 i * gI r 3 j : ℤ) : ℝ)
      = 0 := by rw [h]; norm_num
    push_cast at h'; linarith

lemma gLin_inner (r : Fin 24) (v w : E4) : ⟪gLin r v, gLin r w⟫ = ⟪v, w⟫ := by
  simp only [inner_eq, gLin, LinearMap.coe_mk, AddHom.coe_mk]
  have : ∀ k, (∑ m, (gI r k m : ℝ) / 2 * v m) * (∑ m, (gI r k m : ℝ) / 2 * w m) =
      ∑ i, ∑ j, ((gI r k i : ℝ) / 2 * ((gI r k j : ℝ) / 2)) * (v i * w j) := by
    intro k; rw [Finset.sum_mul_sum]; apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; ring
  simp only [this]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, g_orth_real]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; rw [ite_eq_right (Ne.symm hj)]; ring
  · simp

/-- The map `g_r` as an element of `O(4)`. -/
noncomputable def gO (r : Fin 24) : O4 :=
  let li : E4 →ₗᵢ[ℝ] E4 := ⟨gLin r, fun v => by
    have h := gLin_inner r v v
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h⟩
  li.toLinearIsometryEquiv rfl

lemma gO_apply (r : Fin 24) (v : E4) : gO r v = gLin r v := rfl

theorem gO_U (r s : Fin 24) : gO r (U s) = U (rhoT r s) := by
  ext k
  simp only [gO_apply, gLin, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, U]
  have h := g_maps r s k
  have h' : ((gI r k 0 * ckI s 0 + gI r k 1 * ckI s 1 + gI r k 2 * ckI s 2 +
      gI r k 3 * ckI s 3 : ℤ) : ℝ) =
      ((2 * ckI (rhoT r s) k : ℤ) : ℝ) := by rw [h]
  push_cast at h'
  rw [Fin.sum_univ_four]; linarith

theorem root_pi (r : Fin 24) : root (piT r) = U r := by
  ext k
  simp only [root, U, PiLp.toLp_apply]
  fin_cases r <;> fin_cases k <;> norm_num [rootCoord, piT, ckI, Nat.testBit]

end D4Packing.Capture.Files
