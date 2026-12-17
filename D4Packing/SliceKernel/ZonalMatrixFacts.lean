/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.SliceKernel.Model

/-!
# The zonal matrices: order of a pair, frames, diagonal congruence

Three complements to the zonal matrices `Z_λ` of level two: for the admissible index tuples
(`λ₂ + k` even) the kernel does not depend on the order in which a pair is listed (`Z_swap_left`,
`Z_swap_right`); at two pairs it is a product of powers of inner products and the frame kernel
`Zfr`, the kernel at two `4 × 2` matrices (`Z_pair`, [dLLdMK24, (2.4)]); and its positivity is kept
under a diagonal congruence (`level2_psd_of_eq`).
-/

namespace D4Packing.SliceKernel
open Finset MvPolynomial

noncomputable section

/-! ### The order of a pair -/

theorem al_neg (b : R4) : al (-b) = -al b := by
  simp only [al, Pi.neg_apply, Complex.ofReal_neg]
  ring

theorem be_neg (b : R4) : be (-b) = -be b := by
  simp only [be, Pi.neg_apply, Complex.ofReal_neg]
  ring

theorem T1_neg (b : R4) : T1 (-b) = -T1 b := by
  simp only [T1, al_neg, be_neg, map_neg]
  ring

theorem T2_neg (b : R4) : T2 (-b) = -T2 b := by
  simp only [T2, al_neg, be_neg, map_neg]
  ring

theorem gen_neg_right (l2 m k : ℕ) (a b : R4) :
    gen l2 m k a (-b) = (-1) ^ (l2 + k) * gen l2 m k a b := by
  unfold gen
  rw [T1_neg, T2_neg]
  have h1 : T1 a * -T2 b - -T1 b * T2 a = -(T1 a * T2 b - T1 b * T2 a) := by ring
  have h2 : -T1 b * (X 2 : P4) + -T2 b * (X 3 : P4) = -(T1 b * (X 2 : P4) + T2 b * (X 3 : P4)) := by
    ring
  rw [h1, h2, neg_pow (T1 a * T2 b - T1 b * T2 a), neg_pow (T1 b * (X 2 : P4) + T2 b * (X 3 : P4))]
  ring

theorem dot_comm (x y : R4) : dot x y = dot y x := by
  unfold dot
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

/-- For `l2 + k` even (the admissible tuples of [dLLdMK24, §2.3]) the polynomial of a pair does
not depend on the order of its two points. -/
theorem psi_pair_swap (l1 l2 : ℕ) (t : Tup) (he : Even (l2 + t.k)) (x y : R4) :
    psi l1 l2 t (.pair y x) = psi l1 l2 t (.pair x y) := by
  have hd : dot y x = dot x y := dot_comm y x
  have hs : y + x = x + y := add_comm y x
  have hm : y - x = -(x - y) := (neg_sub x y).symm
  simp only [psi]
  rw [hd, hs, hm, gen_neg_right, he.neg_one_pow, one_mul]

theorem Z_swap_left (l1 l2 : ℕ) (t t' : Tup) (he : Even (l2 + t.k)) (x y : R4) (J' : Sub2) :
    Z l1 l2 t t' (.pair y x) J' = Z l1 l2 t t' (.pair x y) J' := by
  unfold Z
  simp only [Sub2.kap]
  rw [psi_pair_swap l1 l2 t he x y, psi_pair_swap l1 l2 t he (kapPt x) (kapPt y)]

theorem Z_swap_right (l1 l2 : ℕ) (t t' : Tup) (he : Even (l2 + t'.k)) (J : Sub2) (x y : R4) :
    Z l1 l2 t t' J (.pair y x) = Z l1 l2 t t' J (.pair x y) := by
  unfold Z
  simp only [Sub2.kap]
  rw [psi_pair_swap l1 l2 t' he x y, psi_pair_swap l1 l2 t' he (kapPt x) (kapPt y)]

/-! ### The frame kernel and the kernel at two pairs -/

/-- The frame kernel: the kernel of the columns `k`, `k'` at the `4 × 2` matrices `[a b]`,
`[a' b']`. For orthonormal pairs `(a, b)`, `(a', b')` it is the polynomial `p_{k,k'}` of
[dLLdMK24, §3.3] at `S₁ = (⟨a,a'⟩ ⟨a,b'⟩; ⟨b,a'⟩ ⟨b,b'⟩)` (the identity `ZonalAgrees`). -/
def Zfr (l1 l2 k k' : ℕ) (a b a' b' : R4) : ℝ :=
  hermRe (l1 + l2) (l1 - l2) (gen l2 (l1 - l2) k a b) (gen l2 (l1 - l2) k' a' b')
    + hermRe (l1 + l2) (l1 - l2) (gen l2 (l1 - l2) k (kapPt a) (kapPt b))
        (gen l2 (l1 - l2) k' (kapPt a') (kapPt b'))

theorem hermRe_smul (r m : ℕ) (c c' : ℝ) (f g : P4) :
    hermRe r m (C (c : ℂ) * f) (C (c' : ℂ) * g) = c * c' * hermRe r m f g := by
  unfold hermRe
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [coeff_C_mul, coeff_C_mul, map_mul, Complex.conj_ofReal]
  have e : (c : ℂ) * (starRingEnd ℂ) (f.coeff (mon r m a l)) * ((c' : ℂ) * g.coeff (mon r m a l))
      = ((c * c' : ℝ) : ℂ) * ((starRingEnd ℂ) (f.coeff (mon r m a l)) * g.coeff (mon r m a l)) := by
    push_cast
    ring
  rw [e, Complex.re_ofReal_mul]
  ring

theorem kapPt_add (x y : R4) : kapPt (x + y) = kapPt x + kapPt y := by
  funext s
  fin_cases s <;> simp [kapPt] <;> ring

theorem kapPt_sub (x y : R4) : kapPt (x - y) = kapPt x - kapPt y := by
  funext s
  fin_cases s <;> simp [kapPt] <;> ring

theorem dot_kap (x y : R4) : dot (kapPt x) (kapPt y) = dot x y := by
  simp [dot, kapPt, Fin.sum_univ_four]

theorem psi_pair (l1 l2 j k : ℕ) (x y : R4) :
    psi l1 l2 ⟨2, j, k⟩ (.pair x y)
      = C (((dot x y) ^ j : ℝ) : ℂ) * gen l2 (l1 - l2) k (x + y) (x - y) := by
  simp [psi]

/-- The kernel at two pairs: the powers of the inner products times the frame kernel at the
columns `x + y, x − y` and `x' + y', x' − y'` ([dLLdMK24, (2.4)]). -/
theorem Z_pair (l1 l2 j k j' k' : ℕ) (x y x' y' : R4) :
    Z l1 l2 ⟨2, j, k⟩ ⟨2, j', k'⟩ (.pair x y) (.pair x' y')
      = dot x y ^ j * dot x' y' ^ j' * Zfr l1 l2 k k' (x + y) (x - y) (x' + y') (x' - y') := by
  unfold Z Zfr
  simp only [Sub2.kap, psi_pair, hermRe_smul, dot_kap, kapPt_add, kapPt_sub]
  ring

/-! ### Positivity under a diagonal congruence -/

/-- Positivity for a kernel that agrees with the zonal matrices up to a diagonal congruence: if a
kernel `Zf` satisfies `Zf t t' i i' = d t · d t' · Z_λ(J_i, J_{i'})_{t t'}` on the family at hand,
then it is positive against every positive semidefinite block. -/
theorem level2_psd_of_eq (l1 l2 : ℕ) {ι T : Type*} [Fintype T] (tup : T → Tup) (F : Matrix T T ℝ)
    (hF : F.PosSemidef) (I : Finset ι) (J : ι → Sub2) (c : ι → ℝ) (d : T → ℝ)
    (Zf : T → T → ι → ι → ℝ)
    (h : ∀ t t', ∀ i ∈ I, ∀ i' ∈ I,
      Zf t t' i i' = d t * d t' * Z l1 l2 (tup t) (tup t') (J i) (J i')) :
    0 ≤ ∑ i ∈ I, ∑ i' ∈ I, c i * c i' * ∑ t, ∑ t', F t t' * Zf t t' i i' := by
  have hq : ∀ x : T → ℝ, 0 ≤ ∑ t, ∑ t', x t * (d t * F t t' * d t') * x t' := by
    intro x
    refine le_of_le_of_eq (quad_of_psd F hF fun t => d t * x t) ?_
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => by ring
  refine le_of_le_of_eq (level2_kernel_pos l1 l2 tup (fun t t' => d t * F t t' * d t') hq I J c) ?_
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun i' hi' => ?_
  congr 1
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
  rw [h t t' i hi i' hi']
  ring

end

end D4Packing.SliceKernel
