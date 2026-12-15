/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib

/-!
# The zonal matrices of level two

The zonal matrices `Z_λ(J, J')` of the second level of the hierarchy of de Laat, Leijenhorst and
de Muinck Keizer [dLLdMK24, §§2.3–2.4] (arXiv:2404.18794v2), for sets `J, J'` of at most two points
of `ℝ⁴`, in a form without Haar measure: every entry is a weighted Hermitian product of the
coefficient vectors of two explicit polynomials in four variables `v₁, v₂, e₁, e₂`. (This `Z` is
not the zonal harmonic `Z_k` of Section 4.1.) The main result, `level2_psd`, is the positivity
behind the level-two certificates of Proposition 5.7: a kernel assembled from positive
semidefinite blocks and these matrices is a positive kernel on the sets of at most two points.
-/

namespace D4Packing.SliceKernel
open Finset MvPolynomial

noncomputable section

/-- Points of ℝ⁴, by coordinates. -/
abbrev R4 := Fin 4 → ℝ

/-- Polynomials in the four variables `v₁, v₂, e₁, e₂` (the variables `0, 1, 2, 3`) over ℂ. -/
abbrev P4 := MvPolynomial (Fin 4) ℂ

local notation "V₁" => (X (0 : Fin 4) : P4)
local notation "V₂" => (X (1 : Fin 4) : P4)
local notation "E₁" => (X (2 : Fin 4) : P4)
local notation "E₂" => (X (3 : Fin 4) : P4)

/-- `α(x) = x₁ + i x₃` (coordinates numbered from 1). -/
def al (x : R4) : ℂ := (x 0 : ℂ) + (x 2 : ℂ) * Complex.I

/-- `β(x) = x₂ + i x₄`. -/
def be (x : R4) : ℂ := (x 1 : ℂ) + (x 3 : ℂ) * Complex.I

/-- First coordinate of `T_v x = v₁(α, β) + v₂(β̄, −ᾱ)`, a linear form in `v₁, v₂`. -/
def T1 (x : R4) : P4 := C (al x) * V₁ + C (starRingEnd ℂ (be x)) * V₂

/-- Second coordinate of `T_v x`. -/
def T2 (x : R4) : P4 := C (be x) * V₁ - C (starRingEnd ℂ (al x)) * V₂

/-- The generating polynomial of the column `k` of `ρ_λ(T_v [a b])`, `λ = (λ₂ + m, λ₂)`:
`det(M)^{λ₂} (M₁₁e₁ + M₂₁e₂)^{m−k} (M₁₂e₁ + M₂₂e₂)^k` for the 2 × 2 matrix `M` with columns
`T_v a`, `T_v b`. -/
def gen (l2 m k : ℕ) (a b : R4) : P4 :=
  (T1 a * T2 b - T1 b * T2 a) ^ l2 * (T1 a * E₁ + T2 a * E₂) ^ (m - k) * (T1 b * E₁ + T2 b * E₂) ^ k

/-- The reflection `κ = diag(1, −1, −1, −1)` (quaternion conjugation). -/
def kapPt (x : R4) : R4 := ![x 0, -x 1, -x 2, -x 3]

/-- The exponent of the monomial `v₁^a v₂^{r−a} e₁^{m−l} e₂^l`. -/
def mon (r m a l : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 (r - a) + Finsupp.single 2 (m - l) + Finsupp.single 3 l

/-- The weight of the monomial `v₁^a v₂^{r−a} e₁^{m−l} e₂^l`:
`½ · 2^m / ((m+1) C(m,l)) · a! (r−a)! / (r+1)!`. -/
def wt (r m a l : ℕ) : ℝ :=
  (1 / 2) * ((2 : ℝ) ^ m / (((m : ℝ) + 1) * (m.choose l : ℝ)))
    * (((a.factorial : ℝ) * ((r - a).factorial : ℝ)) / ((r + 1).factorial : ℝ))

theorem wt_nonneg (r m a l : ℕ) : 0 ≤ wt r m a l := by
  unfold wt
  positivity

/-- The real part of the weighted Hermitian product of the coefficients of `f` and `g` at the
monomials `v₁^a v₂^{r−a} e₁^{m−l} e₂^l`, `0 ≤ a ≤ r`, `0 ≤ l ≤ m`. -/
def hermRe (r m : ℕ) (f g : P4) : ℝ :=
  ∑ a ∈ range (r + 1), ∑ l ∈ range (m + 1),
    wt r m a l * (starRingEnd ℂ (f.coeff (mon r m a l)) * g.coeff (mon r m a l)).re

/-- A set of at most two points of ℝ⁴, with its points listed (for a pair, in some order). -/
inductive Sub2 : Type
  | empty : Sub2
  | single : R4 → Sub2
  | pair : R4 → R4 → Sub2

/-- The reflection `κ` applied to every point. -/
def Sub2.kap : Sub2 → Sub2
  | .empty => .empty
  | .single x => .single (kapPt x)
  | .pair x y => .pair (kapPt x) (kapPt y)

/-- An index tuple `(i, j, k)` of [dLLdMK24, §2.3]. -/
structure Tup where
  i : ℕ
  j : ℕ
  k : ℕ

/-- The inner product of ℝ⁴. -/
def dot (x y : R4) : ℝ := ∑ s, x s * y s

/-- The coefficient polynomial of the equivariant function `ψ_{λ,(i,j,k)}` of [dLLdMK24, §2.3 and
(2.4)], `λ = (l1, l2)`: `1` at the empty set for `λ = (0,0)`, `i = 0`; at a singleton `{x}`, for
`i = 1`, `gen` at the columns `x, 0` (it is `(T₁(x)e₁ + T₂(x)e₂)^{l1}` when `l2 = 0`, `k = 0`, and
`0` otherwise); at a pair `{x, y}`, for `i = 2`, `⟨x, y⟩^j` times `gen` at the columns `x + y`,
`x − y`. Zero unless the size of the set is `i`. -/
def psi (l1 l2 : ℕ) (t : Tup) : Sub2 → P4
  | .empty => if t.i = 0 ∧ l1 = 0 ∧ l2 = 0 then 1 else 0
  | .single x => if t.i = 1 then gen l2 (l1 - l2) t.k x 0 else 0
  | .pair x y =>
      if t.i = 2 then C ((dot x y : ℝ) : ℂ) ^ t.j * gen l2 (l1 - l2) t.k (x + y) (x - y) else 0

/-- The zonal matrix entry `Z_λ(J, J')_{t, t'}`, `λ = (l1, l2)`: the sum over the two cosets of
`SO(4)` in `O(4)` of the weighted Hermitian products, with `r = l1 + l2`, `m = l1 − l2`. -/
def Z (l1 l2 : ℕ) (t t' : Tup) (J J' : Sub2) : ℝ :=
  hermRe (l1 + l2) (l1 - l2) (psi l1 l2 t J) (psi l1 l2 t' J')
    + hermRe (l1 + l2) (l1 - l2) (psi l1 l2 t J.kap) (psi l1 l2 t' J'.kap)

/-! ### Positivity -/

/-- The real part of the coefficient of `f` at the monomial `v₁^a v₂^{r−a} e₁^{m−l} e₂^l`,
`p = (a, l)`. -/
def cre (r m : ℕ) (f : P4) (p : ℕ × ℕ) : ℝ := (f.coeff (mon r m p.1 p.2)).re

/-- The imaginary part of the same coefficient. -/
def cim (r m : ℕ) (f : P4) (p : ℕ × ℕ) : ℝ := (f.coeff (mon r m p.1 p.2)).im

theorem hermRe_split (r m : ℕ) (f g : P4) :
    hermRe r m f g
      = ∑ p ∈ range (r + 1) ×ˢ range (m + 1), wt r m p.1 p.2 * (cre r m f p * cre r m g p)
        + ∑ p ∈ range (r + 1) ×ˢ range (m + 1), wt r m p.1 p.2 * (cim r m f p * cim r m g p) := by
  unfold hermRe
  rw [Finset.sum_product, Finset.sum_product, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [cre, cim, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem sum4_comm {ι T : Type*} (I : Finset ι) (U : Finset T) (f : ι → ι → T → T → ℝ) :
    ∑ i ∈ I, ∑ i' ∈ I, ∑ t ∈ U, ∑ t' ∈ U, f i i' t t'
      = ∑ t ∈ U, ∑ t' ∈ U, ∑ i ∈ I, ∑ i' ∈ I, f i i' t t' := by
  calc ∑ i ∈ I, ∑ i' ∈ I, ∑ t ∈ U, ∑ t' ∈ U, f i i' t t'
      = ∑ i ∈ I, ∑ t ∈ U, ∑ i' ∈ I, ∑ t' ∈ U, f i i' t t' :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ t ∈ U, ∑ i ∈ I, ∑ i' ∈ I, ∑ t' ∈ U, f i i' t t' := Finset.sum_comm
    _ = ∑ t ∈ U, ∑ i ∈ I, ∑ t' ∈ U, ∑ i' ∈ I, f i i' t t' :=
        Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ t ∈ U, ∑ t' ∈ U, ∑ i ∈ I, ∑ i' ∈ I, f i i' t t' :=
        Finset.sum_congr rfl fun t _ => Finset.sum_comm

/-- A Gram kernel paired with a nonnegative quadratic form is a positive kernel. -/
theorem real_gram {ι T : Type*} [Fintype T] (I : Finset ι) (F : T → T → ℝ)
    (hF : ∀ x : T → ℝ, 0 ≤ ∑ t, ∑ t', x t * F t t' * x t') (c : ι → ℝ) (g : T → ι → ℝ) :
    0 ≤ ∑ i ∈ I, ∑ i' ∈ I, c i * c i' * ∑ t, ∑ t', F t t' * (g t i * g t' i') := by
  have e1 : ∑ i ∈ I, ∑ i' ∈ I, c i * c i' * ∑ t, ∑ t', F t t' * (g t i * g t' i')
      = ∑ i ∈ I, ∑ i' ∈ I, ∑ t, ∑ t', (c i * g t i) * F t t' * (c i' * g t' i') := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    ring
  have e2 : ∑ t, ∑ t', (∑ i ∈ I, c i * g t i) * F t t' * (∑ i' ∈ I, c i' * g t' i')
      = ∑ t, ∑ t', ∑ i ∈ I, ∑ i' ∈ I, (c i * g t i) * F t t' * (c i' * g t' i') := by
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  have e : ∑ i ∈ I, ∑ i' ∈ I, c i * c i' * ∑ t, ∑ t', F t t' * (g t i * g t' i')
      = ∑ t, ∑ t', (∑ i ∈ I, c i * g t i) * F t t' * (∑ i' ∈ I, c i' * g t' i') := by
    rw [e1, e2]
    exact sum4_comm I Finset.univ _
  rw [e]
  exact hF fun t => ∑ i ∈ I, c i * g t i

/-- Taking a finite weighted sum out of the kernel. -/
theorem lin_out {ι T β : Type*} [Fintype T] (I : Finset ι) (s : Finset β) (w : β → ℝ)
    (F : T → T → ℝ) (c : ι → ℝ) (h : β → T → T → ι → ι → ℝ) :
    ∑ i ∈ I, ∑ i' ∈ I, c i * c i' * ∑ t, ∑ t', F t t' * ∑ b ∈ s, w b * h b t t' i i'
      = ∑ b ∈ s, w b * ∑ i ∈ I, ∑ i' ∈ I, c i * c i' * ∑ t, ∑ t', F t t' * h b t t' i i' := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← ih]
    simp only [Finset.sum_insert ha, mul_add, Finset.sum_add_distrib]
    congr 1
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ =>
      Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
    ring

/-- A weighted sum of Gram kernels paired with a nonnegative quadratic form is a positive kernel. -/
theorem gram_pos {ι T β : Type*} [Fintype T] (I : Finset ι) (s : Finset β) (w : β → ℝ)
    (hw : ∀ b, 0 ≤ w b) (F : T → T → ℝ)
    (hF : ∀ x : T → ℝ, 0 ≤ ∑ t, ∑ t', x t * F t t' * x t') (c : ι → ℝ) (g : β → T → ι → ℝ) :
    0 ≤ ∑ i ∈ I, ∑ i' ∈ I, c i * c i' *
        ∑ t, ∑ t', F t t' * ∑ b ∈ s, w b * (g b t i * g b t' i') := by
  rw [lin_out I s w F c (fun b t t' i i' => g b t i * g b t' i')]
  exact Finset.sum_nonneg fun b _ => mul_nonneg (hw b) (real_gram I F hF c (g b))

/-- The zonal matrices are positive, in the form of quadratic forms: for a signature `(l1, l2)`, a
finite family of index tuples, a block `F` whose quadratic form is nonnegative, a finite family `J`
of sets of at most two points of `ℝ⁴` and real weights `c`,
`Σ_{i,i'} c_i c_{i'} Σ_{t,t'} F_{tt'} Z_λ(J_i, J_{i'})_{tt'} ≥ 0`. -/
theorem level2_kernel_pos (l1 l2 : ℕ) {ι T : Type*} [Fintype T] (tup : T → Tup) (F : T → T → ℝ)
    (hF : ∀ x : T → ℝ, 0 ≤ ∑ t, ∑ t', x t * F t t' * x t') (I : Finset ι) (J : ι → Sub2)
    (c : ι → ℝ) :
    0 ≤ ∑ i ∈ I, ∑ i' ∈ I, c i * c i' *
        ∑ t, ∑ t', F t t' * Z l1 l2 (tup t) (tup t') (J i) (J i') := by
  have hw : ∀ p : ℕ × ℕ, 0 ≤ wt (l1 + l2) (l1 - l2) p.1 p.2 := fun p => wt_nonneg _ _ _ _
  have h1 := gram_pos I (range (l1 + l2 + 1) ×ˢ range (l1 - l2 + 1))
    (fun p : ℕ × ℕ => wt (l1 + l2) (l1 - l2) p.1 p.2) hw F hF c
    (fun p t i => cre (l1 + l2) (l1 - l2) (psi l1 l2 (tup t) (J i)) p)
  have h2 := gram_pos I (range (l1 + l2 + 1) ×ˢ range (l1 - l2 + 1))
    (fun p : ℕ × ℕ => wt (l1 + l2) (l1 - l2) p.1 p.2) hw F hF c
    (fun p t i => cim (l1 + l2) (l1 - l2) (psi l1 l2 (tup t) (J i)) p)
  have h3 := gram_pos I (range (l1 + l2 + 1) ×ˢ range (l1 - l2 + 1))
    (fun p : ℕ × ℕ => wt (l1 + l2) (l1 - l2) p.1 p.2) hw F hF c
    (fun p t i => cre (l1 + l2) (l1 - l2) (psi l1 l2 (tup t) (J i).kap) p)
  have h4 := gram_pos I (range (l1 + l2 + 1) ×ˢ range (l1 - l2 + 1))
    (fun p : ℕ × ℕ => wt (l1 + l2) (l1 - l2) p.1 p.2) hw F hF c
    (fun p t i => cim (l1 + l2) (l1 - l2) (psi l1 l2 (tup t) (J i).kap) p)
  simp only [Z, hermRe_split, mul_add, Finset.sum_add_distrib]
  exact add_nonneg (add_nonneg h1 h2) (add_nonneg h3 h4)

theorem quad_of_psd {T : Type*} [Fintype T] (F : Matrix T T ℝ) (hF : F.PosSemidef) (x : T → ℝ) :
    0 ≤ ∑ t, ∑ t', x t * F t t' * x t' := by
  have h := hF.dotProduct_mulVec_nonneg x
  have e : star x ⬝ᵥ (F.mulVec x) = ∑ t, ∑ t', x t * F t t' * x t' := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum, mul_assoc]
  rwa [e] at h

/-- Level-two positivity, the zonal matrices for sets of at most two points being positive
semidefinite: for a signature `λ = (l1, l2)`, a finite family `tup` of index tuples, a positive
semidefinite real matrix `F` indexed by that family, a finite family `J` of sets of at most two
points of `ℝ⁴` and real weights `c`, `Σ_{i,i'} c_i c_{i'} ⟨F, Z_λ(J_i, J_{i'})⟩ ≥ 0`. -/
theorem level2_psd (l1 l2 : ℕ) {ι T : Type*} [Fintype T] (tup : T → Tup) (F : Matrix T T ℝ)
    (hF : F.PosSemidef) (I : Finset ι) (J : ι → Sub2) (c : ι → ℝ) :
    0 ≤ ∑ i ∈ I, ∑ i' ∈ I, c i * c i' *
        ∑ t, ∑ t', F t t' * Z l1 l2 (tup t) (tup t') (J i) (J i') :=
  level2_kernel_pos l1 l2 tup (fun t t' => F t t') (quad_of_psd F hF) I J c

end

end D4Packing.SliceKernel
