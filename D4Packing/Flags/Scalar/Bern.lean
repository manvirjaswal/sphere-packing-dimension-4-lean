/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The Bernstein sign test in one variable

The sign tests of Appendix A.5 for polynomials with integer coefficients on `[0, 1]`, written
for kernel reduction: lists, structural recursion and integer arithmetic only. A polynomial is the
list of its coefficients, lowest degree first. The test writes it in the Bernstein basis, where
nonnegative coefficients suffice, and otherwise halves the interval, rescaled to integer
coefficients. The list operations are generic in the coefficient type `α` (an addition, a zero
and an integer scaling), so that the same code serves `ℤ` (one variable) and `List ℤ` (two
variables, in `Bern2`); soundness is proved through an additive evaluation `ev : α → ℝ`.
-/

namespace D4Packing.Scalar

section Generic

variable {α : Type} (add : α → α → α) (zero : α) (smul : ℤ → α → α)

/-- Coefficientwise sum, the shorter list padded with zeros. -/
def addL : List α → List α → List α
  | [], m => m
  | l, [] => l
  | a :: l, b :: m => add a b :: addL l m

/-- Multiplication by `1 + x`. -/
def mul1x (l : List α) : List α := addL add l (zero :: l)

/-- Taylor shift: the coefficients of `p(1 + x)`. -/
def tsh : List α → List α
  | [] => []
  | a :: l => addL add [a] (mul1x add zero (tsh l))

/-- Multiplies the coefficient of `xⁱ` by `2^(k - i)`; for a list `p` of length at most `k + 1` this
gives `2ᵏ p(x/2)`. -/
def scl : ℕ → List α → List α
  | _, [] => []
  | k, a :: l => smul (2 ^ k) a :: scl (k - 1) l

/-- Multiplication by `x + w` of a homogeneous list, where `c₀ :: c₁ :: …` of length `m + 1` stands
for `Σⱼ cⱼ wʲ x^(m-j)`. -/
def mulXW : List α → List α
  | [] => [zero]
  | c :: r => c :: addHd c (mulXW r)
where
  /-- Adds `a` to the first entry, the coefficient of `x^m`. -/
  addHd (a : α) : List α → List α
    | [] => [a]
    | c :: r => add a c :: r

/-- Conversion to the homogeneous (Bernstein) basis: the polynomial `Σ aₖ xᵏ` of degree at most
`n` becomes `Σₖ aₖ xᵏ (x + w)^(n-k)`, built by `Rₖ = (x + w) Rₖ₋₁ + aₖ xᵏ`. -/
def toB (a : List α) : List α :=
  a.foldl (fun R c => mulXW.addHd add c (mulXW add zero R)) []

end Generic

/-! ## Evaluation and soundness, generic -/

section Sound

variable {α : Type} {add : α → α → α} {zero : α} {smul : ℤ → α → α} {ev : α → ℝ}

/-- The value at `x` of a list of coefficients, lowest degree first, each read through `ev`
(Horner's rule). -/
def pv (ev : α → ℝ) : List α → ℝ → ℝ
  | [], _ => 0
  | a :: l, x => ev a + x * pv ev l x

/-- The value of a homogeneous list at `(x, w)`. -/
def hv (ev : α → ℝ) : List α → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | c :: r, x, w => ev c * x ^ r.length + w * hv ev r x w

variable (hadd : ∀ a b, ev (add a b) = ev a + ev b) (hzero : ev zero = 0)
  (hsmul : ∀ k a, ev (smul k a) = (k : ℝ) * ev a)
include hadd

theorem pv_addL (x : ℝ) : ∀ l m : List α, pv ev (addL add l m) x = pv ev l x + pv ev m x
  | [], m => by simp [addL, pv]
  | a :: l, [] => by simp [addL, pv]
  | a :: l, b :: m => by
    simp only [addL, pv, hadd, pv_addL x l m]; ring

include hzero

theorem pv_mul1x (x : ℝ) (l : List α) : pv ev (mul1x add zero l) x = (1 + x) * pv ev l x := by
  simp only [mul1x, pv_addL hadd, pv, hzero]; ring

theorem pv_tsh (x : ℝ) : ∀ l : List α, pv ev (tsh add zero l) x = pv ev l (1 + x)
  | [] => by simp [tsh, pv]
  | a :: l => by
    simp only [tsh, pv_addL hadd, pv_mul1x hadd hzero, pv_tsh x l, pv]; ring

omit hadd hzero in
include hsmul in
theorem pv_scl (x : ℝ) : ∀ (k : ℕ) (l : List α), l.length ≤ k + 1 →
    pv ev (scl smul k l) x = 2 ^ k * pv ev l (x / 2)
  | _, [], _ => by simp [scl, pv]
  | k, a :: l, h => by
    simp only [scl, pv, hsmul]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain rfl : l = [] := by
        cases l with
        | nil => rfl
        | cons _ _ => simp at h
      simp [scl, pv]
    · rw [pv_scl x (k - 1) l (by simp at h; omega)]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ]; push_cast; ring

omit hzero in
theorem hv_addHd (x w : ℝ) (a : α) : ∀ c : List α, c ≠ [] →
    hv ev (mulXW.addHd add a c) x w = hv ev c x w + ev a * x ^ (c.length - 1)
  | [], h => absurd rfl h
  | c :: r, _ => by simp only [mulXW.addHd, hv, hadd, List.length_cons, Nat.add_sub_cancel]; ring

omit hadd hzero in
theorem length_mulXW' : ∀ c : List α, (mulXW add zero c).length = c.length + 1
  | [] => rfl
  | c :: r => by
    simp only [mulXW, List.length_cons]
    have h := length_mulXW' r
    cases hm : mulXW add zero r with
    | nil => rw [hm] at h; simp at h
    | cons d s => simp [mulXW.addHd]; rw [hm] at h; simpa using h

theorem hv_mulXW (x w : ℝ) : ∀ c : List α, hv ev (mulXW add zero c) x w = (x + w) * hv ev c x w
  | [] => by simp [mulXW, hv, hzero]
  | c :: r => by
    have hne : mulXW add zero r ≠ [] := by
      intro h; have := length_mulXW' (add := add) (zero := zero) r; rw [h] at this; simp at this
    simp only [mulXW, hv]
    rw [hv_addHd hadd x w c _ hne, hv_mulXW x w r]
    have hl : (mulXW.addHd add c (mulXW add zero r)).length = r.length + 1 := by
      cases hm : mulXW add zero r with
      | nil => exact absurd hm hne
      | cons d s =>
        simp [mulXW.addHd]; have := length_mulXW' (add := add) (zero := zero) r; rw [hm] at this
        simpa using this
    rw [hl, length_mulXW' r]; simp only [Nat.add_sub_cancel]; ring

/-- The loop invariant of `toB`, with `w = 1 - x`. -/
theorem hv_foldl (x : ℝ) : ∀ (l R : List α),
    hv ev (l.foldl (fun R c => mulXW.addHd add c (mulXW add zero R)) R) x (1 - x) =
      hv ev R x (1 - x) + x ^ R.length * pv ev l x
  | [], R => by simp [pv]
  | c :: l, R => by
    have hne : mulXW add zero R ≠ [] := by
      intro h; have := length_mulXW' (add := add) (zero := zero) R; rw [h] at this; simp at this
    have hl : (mulXW.addHd add c (mulXW add zero R)).length = R.length + 1 := by
      cases hm : mulXW add zero R with
      | nil => exact absurd hm hne
      | cons d s =>
        simp [mulXW.addHd]; have := length_mulXW' (add := add) (zero := zero) R; rw [hm] at this
        simpa using this
    rw [List.foldl_cons, hv_foldl x l, hl, hv_addHd hadd x (1 - x) c _ hne, hv_mulXW hadd hzero,
      length_mulXW' R]
    simp only [pv, Nat.add_sub_cancel]; ring

theorem hv_toB (x : ℝ) (a : List α) : hv ev (toB add zero a) x (1 - x) = pv ev a x := by
  simp [toB, hv_foldl hadd hzero x a [], hv]

end Sound

theorem hv_nonneg {α : Type} {ev : α → ℝ} {x w : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) :
    ∀ c : List α, (∀ a ∈ c, 0 ≤ ev a) → 0 ≤ hv ev c x w
  | [], _ => by simp [hv]
  | c :: r, h => by
    simp only [hv]
    have h1 := h c (by simp)
    have h2 := hv_nonneg hx hw r (fun a ha => h a (by simp [ha]))
    positivity

/-! ## One variable -/

/-- The addition of integers, the operation `add` of the generic list operations for `ℤ`. -/
abbrev zadd : ℤ → ℤ → ℤ := (· + ·)
/-- The multiplication of integers, the integer scaling `smul` of the generic list operations for
`ℤ`. -/
abbrev zsmul : ℤ → ℤ → ℤ := (· * ·)

/-- The real value at `x` of a polynomial with integer coefficients. -/
def ev1 (p : List ℤ) (x : ℝ) : ℝ := pv (fun a : ℤ => (a : ℝ)) p x

/-- The sign test in one variable on `[0, 1]`: the Bernstein coefficients are nonnegative, or, while
the depth `f` lasts, both halves of the interval pass. -/
def chk1 : ℕ → List ℤ → Bool
  | 0, p => (toB zadd 0 p).all (fun c => decide (0 ≤ c))
  | f + 1, p => (toB zadd 0 p).all (fun c => decide (0 ≤ c)) ||
      (chk1 f (scl zsmul (p.length - 1) p) && chk1 f (tsh zadd 0 (scl zsmul (p.length - 1) p)))

/-- A polynomial whose Bernstein coefficients are nonnegative is nonnegative on `[0, 1]`. -/
theorem bern_nonneg1 (p : List ℤ) (h : (toB zadd 0 p).all (fun c => decide (0 ≤ c)) = true)
    (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ ev1 p x := by
  have e := hv_toB (ev := fun a : ℤ => (a : ℝ)) (add := zadd) (zero := 0)
    (fun a b => by simp) (by simp) x p
  unfold ev1; rw [← e]
  apply hv_nonneg h0 (by linarith)
  intro a ha
  have := List.all_eq_true.mp h a ha
  simpa using this

end D4Packing.Scalar
