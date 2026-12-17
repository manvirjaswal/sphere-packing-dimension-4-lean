/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.SliceKernel.Model
import D4Packing.SliceKernel.ZonalMatrixFacts
import D4Packing.SliceKernel.ZonalStatement

/-!
# The zonal matrices by the evaluation rule

From the zonal identity `ZonalAgrees p` to the entries of the zonal matrices at pairs and
singletons, in the terms of the evaluation rule `p` of the deposit's zonal polynomials
(`Z_pair_of_zonal`, `Z_single_single_of_zonal`, `Z_pair_single_of_zonal`); and the symmetry of the
zonal matrices (`Z_symm`).
-/

namespace D4Packing.SliceKernel
open Finset MvPolynomial

noncomputable section

theorem hermRe_symm (r m : ℕ) (f g : P4) : hermRe r m f g = hermRe r m g f := by
  unfold hermRe
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem Z_symm (l1 l2 : ℕ) (t t' : Tup) (J J' : Sub2) : Z l1 l2 t t' J J' = Z l1 l2 t' t J' J := by
  unfold Z
  rw [hermRe_symm _ _ (psi l1 l2 t J), hermRe_symm _ _ (psi l1 l2 t J.kap)]

theorem Zfr_symm (l1 l2 k k' : ℕ) (a b a' b' : R4) :
    Zfr l1 l2 k k' a b a' b' = Zfr l1 l2 k' k a' b' a b := by
  unfold Zfr
  rw [hermRe_symm _ _ (gen l2 (l1 - l2) k a b),
    hermRe_symm _ _ (gen l2 (l1 - l2) k (kapPt a) (kapPt b))]

theorem dot_add_sub (x y : R4) : dot (x + y) (x - y) = dot x x - dot y y := by
  simp only [dot, Fin.sum_univ_four, Pi.add_apply, Pi.sub_apply]
  ring

theorem kapPt_zero : kapPt 0 = 0 := by
  funext s
  fin_cases s <;> simp [kapPt]

theorem dot_zero_right (x : R4) : dot x 0 = 0 := by
  simp [dot]

/-- The kernel at two pairs of points of equal norms, by the evaluation rule `p` (under the zonal
identity for `p`): for `k2 ≤ k1`, the entry at the tuples `(2, j, k1)`, `(2, j', k2)` is
`⟨x,y⟩^j ⟨x',y'⟩^{j'} · p(σ, ν)` at
`σ = (⟨x+y,x'+y'⟩, ⟨x−y,x'+y'⟩, ⟨x+y,x'−y'⟩, ⟨x−y,x'−y'⟩)` and
`ν = (|x+y|², |x−y|², |x'+y'|², |x'−y'|²)`. No condition excludes `x = −y`. -/
theorem Z_pair_of_zonal (p : ℕ → ℕ → ℕ → ℕ → (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ)
    (hp : ZonalAgrees p) (l1 l2 j k1 j' k2 : ℕ) (h21 : l2 ≤ l1) (h14 : l1 + l2 ≤ 14)
    (hk : k2 ≤ k1) (hk1 : k1 ≤ l1 - l2) (he1 : Even (l2 + k1)) (he2 : Even (l2 + k2))
    (x y x' y' : R4) (hxy : dot x x = dot y y) (hxy' : dot x' x' = dot y' y') :
    Z l1 l2 ⟨2, j, k1⟩ ⟨2, j', k2⟩ (.pair x y) (.pair x' y')
      = dot x y ^ j * dot x' y' ^ j' *
        p l1 l2 k1 k2
          ![dot (x + y) (x' + y'), dot (x - y) (x' + y'), dot (x + y) (x' - y'),
            dot (x - y) (x' - y')]
          ![dot (x + y) (x + y), dot (x - y) (x - y), dot (x' + y') (x' + y'),
            dot (x' - y') (x' - y')] := by
  have o : dot (x + y) (x - y) = 0 := by rw [dot_add_sub, hxy, sub_self]
  have o' : dot (x' + y') (x' - y') = 0 := by rw [dot_add_sub, hxy', sub_self]
  rw [Z_pair, hp l1 l2 k1 k2 h21 h14 hk hk1 he1 he2 _ _ _ _ o o']

theorem psi_single (l1 : ℕ) (x : R4) : psi l1 0 ⟨1, 0, 0⟩ (.single x) = gen 0 (l1 - 0) 0 x 0 := by
  simp [psi]

/-- The kernel at two singletons (signature `(l1, 0)`, tuple `(1, 0, 0)`) is the frame kernel at the
columns `x, 0` and `x', 0`. -/
theorem Z_single_single (l1 : ℕ) (x x' : R4) :
    Z l1 0 ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ (.single x) (.single x') = Zfr l1 0 0 0 x 0 x' 0 := by
  unfold Z Zfr
  simp only [Sub2.kap, psi_single, kapPt_zero]

/-- The kernel at a pair and a singleton. -/
theorem Z_pair_single (l1 j k : ℕ) (x y x' : R4) :
    Z l1 0 ⟨2, j, k⟩ ⟨1, 0, 0⟩ (.pair x y) (.single x')
      = dot x y ^ j * Zfr l1 0 k 0 (x + y) (x - y) x' 0 := by
  have h1 : ∀ g : P4, hermRe (l1 + 0) (l1 - 0) (C ((dot x y ^ j : ℝ) : ℂ) *
      gen 0 (l1 - 0) k (x + y) (x - y)) g
      = dot x y ^ j * hermRe (l1 + 0) (l1 - 0) (gen 0 (l1 - 0) k (x + y) (x - y)) g := by
    intro g
    have h := hermRe_smul (l1 + 0) (l1 - 0) (dot x y ^ j) 1 (gen 0 (l1 - 0) k (x + y) (x - y)) g
    simpa using h
  have h2 : ∀ g : P4, hermRe (l1 + 0) (l1 - 0)
        (C ((dot x y ^ j : ℝ) : ℂ) * gen 0 (l1 - 0) k (kapPt x + kapPt y) (kapPt x - kapPt y)) g
      = dot x y ^ j *
        hermRe (l1 + 0) (l1 - 0) (gen 0 (l1 - 0) k (kapPt x + kapPt y) (kapPt x - kapPt y)) g := by
    intro g
    have h := hermRe_smul (l1 + 0) (l1 - 0) (dot x y ^ j) 1
      (gen 0 (l1 - 0) k (kapPt x + kapPt y) (kapPt x - kapPt y)) g
    simpa using h
  unfold Z Zfr
  simp only [Sub2.kap, psi_single, psi_pair, kapPt_zero, dot_kap, kapPt_add, kapPt_sub, h1, h2]
  ring

/-- The kernel at two singletons by the evaluation rule (under the zonal identity): `p` at
`σ = (⟨x,x'⟩, 0, 0, 0)`, `ν = (|x|², 0, |x'|², 0)`. (The certificates' assembly evaluates the
singleton `{x}` as the pair `{x, x}`, that is at the columns `2x, 0`, which multiplies this row by
`2^{l1}`.) -/
theorem Z_single_single_of_zonal (p : ℕ → ℕ → ℕ → ℕ → (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ)
    (hp : ZonalAgrees p) (l1 : ℕ) (h14 : l1 ≤ 14) (x x' : R4) :
    Z l1 0 ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ (.single x) (.single x')
      = p l1 0 0 0 ![dot x x', dot 0 x', dot x 0, dot 0 0]
          ![dot x x, dot 0 0, dot x' x', dot 0 0] := by
  rw [Z_single_single, hp l1 0 0 0 (Nat.zero_le _) (by omega) (le_refl _) (Nat.zero_le _)
    (by decide) (by decide) x 0 x' 0 (dot_zero_right x) (dot_zero_right x')]

/-- The kernel at a pair of points of equal norms and a singleton by the evaluation rule (under the
zonal identity): `⟨x,y⟩^j · p` at `σ = (⟨x+y,x'⟩, ⟨x−y,x'⟩, 0, 0)`,
`ν = (|x+y|², |x−y|², |x'|², 0)`. -/
theorem Z_pair_single_of_zonal (p : ℕ → ℕ → ℕ → ℕ → (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ)
    (hp : ZonalAgrees p) (l1 j k : ℕ) (h14 : l1 ≤ 14) (hk : k ≤ l1) (he : Even k)
    (x y x' : R4) (hxy : dot x x = dot y y) :
    Z l1 0 ⟨2, j, k⟩ ⟨1, 0, 0⟩ (.pair x y) (.single x')
      = dot x y ^ j *
        p l1 0 k 0 ![dot (x + y) x', dot (x - y) x', dot (x + y) 0, dot (x - y) 0]
          ![dot (x + y) (x + y), dot (x - y) (x - y), dot x' x', dot 0 0] := by
  have o : dot (x + y) (x - y) = 0 := by rw [dot_add_sub, hxy, sub_self]
  rw [Z_pair_single, hp l1 0 k 0 (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega)
    (by simpa using he) (by decide) _ _ _ _ o (dot_zero_right x')]

end

end D4Packing.SliceKernel
