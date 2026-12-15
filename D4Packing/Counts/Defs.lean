/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Basic.Weight

/-!
# The statements of Sections 3 and 6, and the inequality of Theorem 1.4

The half-norm weight `g`, the inner radius `ρ`, the 51 pairs of Theorem 3.1, and the statements of
Propositions 3.5, 3.7 and 3.8, of Theorem 6.12 and of the inequality of Theorem 1.4, each as
printed. As in Section 3, the statements about points with mutual distances at least `1` use the
half-norm `h = |y|/2`. A point is inner if its norm is at most `ρ = √(2000/447)`, that is, if its
half-norm is at most `r_w = ρ/2`.
-/

namespace D4Packing.PackingBounds

open Real Finset

/-- The Euclidean space `ℝ⁴`. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The weight in half-norms, `g(h) = G(2h)`, which is `((33 − 25h)/8)²` for `1 ≤ h ≤ 1.32` (Section
3). -/
noncomputable def g (h : ℝ) : ℝ := G (2 * h)

/-- `ρ = √(2000/447) = 2.1152…`: a point is inner if its norm is at most `ρ`. -/
noncomputable def ρ : ℝ := √(2000 / 447)

/-- `r_w = ρ/2 = √(500/447)`: a point is inner if its half-norm is at most `r_w`. -/
noncomputable def r_w : ℝ := √(500 / 447)

/-- The 51 pairs `(n, N)` of Theorem 3.1: `n` points of positive weight, `N` of them inner. -/
def inTable (n N : ℕ) : Prop :=
  (n = 25 ∧ 23 ≤ N ∧ N ≤ 25) ∨ (n = 26 ∧ 21 ≤ N ∧ N ≤ 25) ∨ (n = 27 ∧ 20 ≤ N ∧ N ≤ 26) ∨
  (n = 28 ∧ 20 ≤ N ∧ N ≤ 27) ∨ (n = 29 ∧ 20 ≤ N ∧ N ≤ 27) ∨ (n = 30 ∧ 21 ≤ N ∧ N ≤ 27) ∨
  (n = 31 ∧ 21 ≤ N ∧ N ≤ 27) ∨ (n = 32 ∧ 22 ≤ N ∧ N ≤ 27)

/-- Mutual distances at least `c`, for a family of points. -/
def Sep {n : ℕ} (c : ℝ) (z : Fin n → E4) : Prop := ∀ i j, i ≠ j → c ≤ dist (z i) (z j)

/-- Mutual distances at least `c`, for a finite set of points. -/
def SepSet (c : ℝ) (Z : Finset E4) : Prop := ∀ z ∈ Z, ∀ w ∈ Z, z ≠ w → c ≤ dist z w

/-- The rows `(m, R)` of Proposition 3.5. -/
noncomputable def nearRows : List (ℕ × ℝ) :=
  [(28, 1.110), (29, 1.160), (30, 1.200), (31, 1.235), (32, 1.265)]

/-- **Proposition 3.5.** For `(m, R) = (28, 1.110)`, `(29, 1.160)`, `(30, 1.200)`, `(31, 1.235)` and
`(32, 1.265)`, every `m` points `z` with norms `h = |z|` in `[1, R]` and mutual distances at least
`1` have `Σ g(h_i) < 24`. -/
def PropNear : Prop :=
  ∀ r ∈ nearRows, ∀ Z : Finset E4, Z.card = r.1 → (∀ z ∈ Z, 1 ≤ ‖z‖ ∧ ‖z‖ ≤ r.2) → SepSet 1 Z →
    ∑ z ∈ Z, g ‖z‖ < 24

/-- **Proposition 3.7.** Let `𝒵` be a set of points `z` with norms `h = |z|` in `[1, R]` and mutual
distances at least `1`. (a) If `(|𝒵|, R)` is `(25, 1.021)`, `(26, 1.070)` or `(27, 1.100)`, then
`Σ g < 24`. (b) If `(|𝒵|, n₀, R)` is `(28, 19, 1.32)`, `(29, 19, 1.32)`, `(30, 20, 1.32)`,
`(31, 20, 1.32)` or `(32, 21, 1.32)`, and at most `n₀` points of `𝒵` are inner, then `Σ g < 24`.
(Here `n₀` is `a`, and inner means `h ≤ r_w`.)
-/
def PropMixed : Prop :=
  (∀ (k : ℕ) (R : ℝ), (k, R) ∈ ([(25, 1.021), (26, 1.070), (27, 1.100)] : List (ℕ × ℝ)) →
    ∀ Z : Finset E4, Z.card = k → (∀ z ∈ Z, 1 ≤ ‖z‖ ∧ ‖z‖ ≤ R) → SepSet 1 Z → ∑ z ∈ Z, g ‖z‖ < 24) ∧
  (∀ (k a : ℕ) (R : ℝ),
    (k, a, R) ∈ ([(28, 19, 1.32), (29, 19, 1.32), (30, 20, 1.32), (31, 20, 1.32), (32, 21, 1.32)] :
      List (ℕ × ℕ × ℝ)) →
    ∀ Z : Finset E4, Z.card = k → (∀ z ∈ Z, 1 ≤ ‖z‖ ∧ ‖z‖ ≤ R) → SepSet 1 Z →
      (Z.filter (fun z => ‖z‖ ≤ r_w)).card ≤ a → ∑ z ∈ Z, g ‖z‖ < 24)

/-- **Proposition 3.8.** Let `Y` be a set of `n ≥ 33` points of `ℝ⁴` with norms in `[2, 2.572730]`
and mutual distances at least `2`. Then `Σ_y K₁(|y|) < 23.996`. The paper states
`Σ_y K₁(|y|) < 24`; this is the stronger bound, which `Reduction.prop33_of_checks` proves. -/
def Prop33 : Prop :=
  ∀ Y : Finset E4, 33 ≤ Y.card → (∀ y ∈ Y, 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2.572730) → SepSet 2 Y →
    ∑ y ∈ Y, K1 ‖y‖ < 23.996

/-- **Theorem 6.12.** Let `(n, N)` be one of the 51 pairs of Theorem 3.1, and let `Y` be a set of
`n` points of `ℝ⁴` with norms in `[2, ζ)` and mutual distances at least `2`, of which `N` are inner.
Then `Σ_{y∈Y} K₁(|y|) < 24`. (Here `Y` is a family `y : Fin n → ℝ⁴` listed by nondecreasing norm, as
in Section 6; every finite set can be so listed.) -/
def ThmCases : Prop :=
  ∀ n N : ℕ, inTable n N → ∀ y : Fin n → E4, Monotone (fun i => ‖y i‖) →
    (∀ i, 2 ≤ ‖y i‖ ∧ ‖y i‖ < ζ) → Sep 2 y →
    (univ.filter (fun i => ‖y i‖ ≤ ρ)).card = N → ∑ i, K1 ‖y i‖ < 24

/-- **Theorem 1.4, the inequality.** Let `Y ⊂ ℝ⁴` be a set with `|y| ≥ 2` for every `y ∈ Y` and
`|y − y'| ≥ 2` for all distinct `y, y' ∈ Y`. Then `Σ_{y∈Y} K₁(|y|) ≤ 24`. The statement also says
that only finitely many terms are nonzero, so that the sum is a finite sum. -/
def ThmCount : Prop :=
  ∀ Y : Set E4, (∀ y ∈ Y, 2 ≤ ‖y‖) → (∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → 2 ≤ dist y y') →
    (Function.support (fun y : Y => K1 ‖(y : E4)‖)).Finite ∧ ∑' y : Y, K1 ‖(y : E4)‖ ≤ 24

end D4Packing.PackingBounds
