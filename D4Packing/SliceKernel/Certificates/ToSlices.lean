/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.SliceKernel.Certificates.Expand
import D4Packing.Capture.Certificate

/-!
# The level-two inequality on a code

For a level-two certificate of Proposition 5.7 (Section D.6) whose constant `K(∅,∅)` and
polynomials `𝒜₂K₁, …, 𝒜₂K₄` are the sums of the kernel over the unions of `1, 2, 3, 4` unit vectors
(`KernelMatches`), the positivity of the kernel with the replaced trivial block gives the inequality
`KernelStep` on every code: `0 ≤ K(∅,∅) + Σ_{S ⊆ 𝒞, 1 ≤ |S| ≤ 4} 𝒜₂K(S)`, `|𝒞| = 24`
(`kernelStep_of_match`).
-/

namespace D4Packing.SlicePolynomials
open Finset D4Packing.SliceKernel D4Packing.Capture D4Packing.Capture.Comb
open scoped RealInnerProductSpace

noncomputable section

/-- The certificate's polynomials are the sums of a kernel `K` on the sets of at most two points
over unions: `k1p` … `k4p` sum `K` over the ordered pairs of sets of at most two of `k` points
whose union is all `k`. -/
structure KernelMatches (C : SliceCertSem) (K : Sub2 → Sub2 → ℝ) : Prop where
  /-- `K(∅,∅)` is the certificate's constant. -/
  K0 : C.K0 = K .empty .empty
  /-- At every unit vector, `𝒜₂K₁` is the sum over the unions of one point. -/
  A1 : ∀ x : R4, dot x x = 1 → C.A1 = k1p K x
  /-- At all unit vectors, `𝒜₂K₂` at their inner product is the sum over the unions of two
  points. -/
  A2 : ∀ x y : R4, dot x x = 1 → dot y y = 1 → C.A2 (dot x y) = k2p K x y
  /-- At all unit vectors, `𝒜₂K₃` at their inner products in the order `(1,2), (1,3), (2,3)` is the
  sum over the unions of three points. -/
  A3 : ∀ x y z : R4, dot x x = 1 → dot y y = 1 → dot z z = 1 →
    C.A3 (dot x y) (dot x z) (dot y z) = k3p K x y z
  /-- At all unit vectors, `𝒜₂K₄` at their inner products in the order `(1,2), (1,3), …, (3,4)` is
  the sum over the unions of four points. -/
  A4 : ∀ x y z w : R4, dot x x = 1 → dot y y = 1 → dot z z = 1 → dot w w = 1 →
    C.A4 (dot x y) (dot x z) (dot x w) (dot y z) (dot y w) (dot z w) = k4p K x y z w

/-- The coordinates of a point of `E4`. -/
def crd (w : E4) : R4 := WithLp.ofLp w

theorem inner_eq_dot (v w : E4) : ⟪v, w⟫ = dot (crd v) (crd w) := by
  simp only [PiLp.inner_apply, crd, dot, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem dot_crd_self (w : E4) (h : ‖w‖ = 1) : dot (crd w) (crd w) = 1 := by
  rw [← inner_eq_dot, real_inner_self_eq_norm_sq, h, one_pow]

/-- The inequality of the proof of Proposition 5.7 on a code, from the positivity of the kernel
with the replaced trivial block: if the certificate's constant and polynomials are the sums over
unions of the kernel with positive semidefinite blocks `F a` (`a ∈ S`) and the trivial block
`0 ⊕ D̂ + v_N bᵗ + b v_Nᵗ`, `N = 24`, with `D̂` positive semidefinite, then for every code `W` of 24
points, `0 ≤ K(∅,∅) + 24 𝒜₂K₁ + Σ_{i<j} 𝒜₂K₂ + Σ_{i<j<k} 𝒜₂K₃ + Σ_{i<j<k<l} 𝒜₂K₄`. -/
theorem kernelStep_of_match {Λ : Type*} (C : SliceCertSem) (S : Finset Λ) (l1 l2 : Λ → ℕ)
    (T : Λ → Type*) [∀ a, Fintype (T a)] (tup : ∀ a, T a → Tup) (F : ∀ a, Matrix (T a) (T a) ℝ)
    (hF : ∀ a ∈ S, (F a).PosSemidef) (Dh : Matrix (Fin 10) (Fin 10) ℝ) (hD : Dh.PosSemidef)
    (b : Fin 11 → ℝ) (hM : KernelMatches C (KernR S l1 l2 T tup F 24 Dh b)) : KernelStep C := by
  intro W hW
  set K := KernR S l1 l2 T tup F 24 Dh b with hK
  set V : Fin 24 → R4 := fun i => crd (W i) with hV
  have hu : ∀ i, dot (V i) (V i) = 1 := fun i => dot_crd_self (W i) (hW.1 i)
  have hpos := kernR_pos_code S l1 l2 T tup F hF 24 Dh hD b V
  rw [index_expansion K V] at hpos
  have e0 : C.K0 = K .empty .empty := hM.K0
  have e1 : (24 : ℝ) * C.A1 = ∑ a, k1p K (V a) := by
    rw [Finset.sum_congr rfl fun a _ => (hM.A1 (V a) (hu a)).symm]
    simp
  have e2 : s2 (fun i j => C.A2 ⟪W i, W j⟫) = s2 (fun a b => k2p K (V a) (V b)) := by
    congr 1
    funext i j
    rw [inner_eq_dot]
    exact hM.A2 _ _ (hu i) (hu j)
  have e3 : s3 (fun i j k => C.A3 ⟪W i, W j⟫ ⟪W i, W k⟫ ⟪W j, W k⟫)
      = s3 (fun a b c => k3p K (V a) (V b) (V c)) := by
    congr 1
    funext i j k
    simp only [inner_eq_dot]
    exact hM.A3 _ _ _ (hu i) (hu j) (hu k)
  have e4 : s4 (fun i j k l =>
      C.A4 ⟪W i, W j⟫ ⟪W i, W k⟫ ⟪W i, W l⟫ ⟪W j, W k⟫ ⟪W j, W l⟫ ⟪W k, W l⟫)
      = s4 (fun a b c d => k4p K (V a) (V b) (V c) (V d)) := by
    congr 1
    funext i j k l
    simp only [inner_eq_dot]
    exact hM.A4 _ _ _ _ (hu i) (hu j) (hu k) (hu l)
  rw [e0, e1, e2, e3, e4]
  exact hpos

end

end D4Packing.SlicePolynomials
