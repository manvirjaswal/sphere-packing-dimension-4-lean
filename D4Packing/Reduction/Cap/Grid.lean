/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs

/-!
# The branch and bound of the proof of Lemma 3.2, in integers

The constants `E = 2^20`, `T = 500E⁹`, `L₀ = ⌊607E/1000⌋` and `80T/E²`, the polynomial
`P(ϖ) = Tg_M(ϖ/E)` with integer coefficients and its derivative, the quantities `Γ(v)` and `U(v)`
of a vector `v` of nonnegative integers, the trees of splits, and the Boolean checker `check`.
A box is a pair of integer vectors `lo ≤ hi`. The checker recomputes every box from the splits,
and accepts a leaf if its box is empty or its test holds: `top` is test (V), `norm` and `square`
are the two inequalities of test (X), and `taylor` is test (D).
-/

namespace D4Packing.CapLemma

open Finset

/-- `E = 2^20`, the scale of the grid. -/
def Bg : ℤ := 2 ^ 20
/-- `T = 500E⁹`. -/
def Tg : ℤ := 500 * 2 ^ 180
/-- `L₀ = ⌊607E/1000⌋`. -/
def Lg : ℤ := 636485
/-- The coefficient `80T/E²` of `ψ_i²` in test (D). -/
def Kg : ℤ := 80 * 500 * 2 ^ 140

/-- `P(ϖ) = Tg_M(ϖ/E)`, a polynomial with integer coefficients. -/
def Pz (z : ℤ) : ℤ :=
  -26880 * z ^ 9 + 53760 * z ^ 7 * Bg ^ 2 - 35280 * z ^ 5 * Bg ^ 4 + 8192 * z ^ 4 * Bg ^ 5 +
    4916 * z ^ 3 * Bg ^ 6 - 2064 * z ^ 2 * Bg ^ 7 + 217 * z * Bg ^ 8 - 8 * Bg ^ 9

/-- The derivative `P′(ϖ)`. -/
def dPz (z : ℤ) : ℤ :=
  -241920 * z ^ 8 + 376320 * z ^ 6 * Bg ^ 2 - 176400 * z ^ 4 * Bg ^ 4 + 32768 * z ^ 3 * Bg ^ 5 +
    14748 * z ^ 2 * Bg ^ 6 - 4128 * z * Bg ^ 7 + 217 * Bg ^ 8

/-- The `i`-th entry of a vector `v`, extended by zeros beyond its length. -/
def vget (v : List ℕ) (i : ℕ) : ℕ := v.getD i 0

/-- The least entry `v_min` of a nonempty list (`0` for the empty list). -/
def lmin : List ℕ → ℕ
  | [] => 0
  | [a] => a
  | a :: b :: l => min a (lmin (b :: l))

/-- `Γ(v) = 10((Σ_i v_i)² + Σ_i v_i²) − [n ≥ 5](3n(n − 1)/2)v_min²`, with `n` the length of `v`. -/
def gram (v : List ℕ) : ℤ :=
  10 * ((∑ i ∈ range v.length, (vget v i : ℤ)) ^ 2 + ∑ i ∈ range v.length, (vget v i : ℤ) ^ 2) -
    (if 5 ≤ v.length then ((3 * v.length * (v.length - 1) / 2 : ℕ) : ℤ) * (lmin v : ℤ) ^ 2 else 0)

/-- `U(v) = 1 + ⌊√⌊Γ(v)E²/20⌋⌋`. -/
def Uv (v : List ℕ) : ℤ := (Nat.sqrt ((gram v * Bg ^ 2 / 20).toNat) : ℤ) + 1

/-- `v · ϖ = Σ_i v_i ϖ_i`, over the length of `v`. -/
def dotZ (v : List ℕ) (x : ℕ → ℤ) : ℤ := ∑ i ∈ range v.length, (vget v i : ℤ) * x i

/-- A vector `v` with its trailing zeros removed. -/
def trim (v : List ℕ) : List ℕ := (v.reverse.dropWhile (fun a => a == 0)).reverse

/-- A tree of splits: a split of the coordinate `k` at `q`, or a leaf naming its test with its
data, a vector `v` and, for test (D), the integer `c`. -/
inductive CapTree where
  | top : CapTree
  | norm : List ℕ → CapTree
  | square : List ℕ → CapTree
  | taylor : List ℕ → ℕ → CapTree
  | split : ℕ → ℤ → CapTree → CapTree → CapTree

/-- The upper corner of the child of a split that lowers `hi_j` to `min{hi_j, q}` for `j ≥ k`. -/
def lowerHi (k : ℕ) (z : ℤ) (hi : ℕ → ℤ) : ℕ → ℤ := fun j => if k ≤ j then min (hi j) z else hi j
/-- The lower corner of the child of a split that raises `lo_j` to `max{lo_j, q}` for `j ≤ k`. -/
def upperLo (k : ℕ) (z : ℤ) (lo : ℕ → ℤ) : ℕ → ℤ := fun j => if j ≤ k then max (lo j) z else lo j

/-- The box `[lo, hi]` is empty: `hi_i < lo_i` for some coordinate `i < m`. -/
def boxEmpty (m : ℕ) (lo hi : ℕ → ℤ) : Bool := (List.range m).any (fun i => decide (hi i < lo i))

/-- The midpoint `ϖ̂_i = ⌊(lo_i + hi_i)/2⌋`. -/
def mid (lo hi : ℕ → ℤ) (i : ℕ) : ℤ := (lo i + hi i) / 2

/-- The left side of test (D) on the box `[lo, hi]`, for the vector `w` and the integer `c`, with
`ψ_i = hi_i − ϖ̂_i` written as `max{hi_i − ϖ̂_i, ϖ̂_i − lo_i}`. -/
def taylorBound (m : ℕ) (lo hi : ℕ → ℤ) (w : List ℕ) (c : ℕ) : ℤ :=
  (∑ i ∈ range m, (Pz (mid lo hi i) + Kg * (max (hi i - mid lo hi i) (mid lo hi i - lo i)) ^ 2)) +
    (c : ℤ) * (Uv w - ∑ i ∈ range m, (vget w i : ℤ) * mid lo hi i) +
    ∑ i ∈ range m, max ((dPz (mid lo hi i) - c * vget w i) * (hi i - mid lo hi i))
      ((dPz (mid lo hi i) - c * vget w i) * (lo i - mid lo hi i))

/-- The test named by a leaf, on the box `[lo, hi]` with `m` coordinates: (V) for `top`, the two
inequalities of (X) for `norm` and `square`, and (D) for `taylor`, each with a nonzero trimmed
vector of length at most `m` and `Γ ≥ 0`. -/
def leafOK (m : ℕ) (lo hi : ℕ → ℤ) : CapTree → Bool
  | .top => decide (10 * ∑ i ∈ range m, Pz (hi i) ≤ 61 * Tg)
  | .norm v => decide (trim v ≠ [] ∧ v.length ≤ m ∧ 0 ≤ gram (trim v) ∧
      Uv (trim v) ≤ dotZ (trim v) lo)
  | .square v => decide (trim v ≠ [] ∧ v.length ≤ m ∧ 0 ≤ gram (trim v) ∧
      20 * Bg ^ 2 < 40 * dotZ (trim v) lo - gram (trim v))
  | .taylor v c => decide (trim v ≠ [] ∧ v.length ≤ m ∧ 0 ≤ gram (trim v) ∧
      10 * taylorBound m lo hi (trim v) c ≤ 61 * Tg)
  | .split _ _ _ _ => false

/-- The checker: it recomputes the boxes of the children at every split and tests every leaf whose
box is not empty. -/
def check (m : ℕ) : CapTree → (ℕ → ℤ) → (ℕ → ℤ) → Bool
  | .split k z l r, lo, hi => decide (k < m) && check m l lo (lowerHi
      k z hi) && check m r (upperLo k z lo) hi
  | t, lo, hi => boxEmpty m lo hi || leafOK m lo hi t

end D4Packing.CapLemma
