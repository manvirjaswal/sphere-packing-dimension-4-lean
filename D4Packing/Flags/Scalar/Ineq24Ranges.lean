/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq24Poly

/-!
# The polynomials of (2.4) on two ranges of `B`

The polynomial `G` of (2.4) on `B ∈ [0, 7/20]` with `P = 0` and on `B ∈ [7/20, 1]` with
`P = P_w(1−B)`, each at `κ₁ = 1/π_hi` and at `κ₁ = 1/π_lo`, with `κ₂ = 1/π_hi²`, for the bounds
`π_lo < π < π_hi` to twenty decimals; the variables are `(ξ, t)` in the unit square, `B = b₀ + l t`.
Since `G` is affine in `κ₁` and increasing in `κ₂`, the sign tests of these four polynomials and of
`q4G2` give `G ≥ 0` at `κ₁ = 1/π`, `κ₂ = 1/π²`.
-/

namespace D4Packing.Scalar

/-- `G` on `B ∈ [0, 7/20]` with `P = 0`, at `κ₁ = 1/π_hi`, `κ₂ = 1/π_hi²`. -/
def q4R1lo : P2 := regionY 0 (7 / 20) (q4Gk [] (1 / piHi) (1 / piHi ^ 2))
/-- `G` on `B ∈ [0, 7/20]` with `P = 0`, at `κ₁ = 1/π_lo`, `κ₂ = 1/π_hi²`. -/
def q4R1hi : P2 := regionY 0 (7 / 20) (q4Gk [] (1 / piLo) (1 / piHi ^ 2))
/-- `G` on `B ∈ [7/20, 1]` with `P = P_w(1−B)`, at `κ₁ = 1/π_hi`, `κ₂ = 1/π_hi²`. -/
def q4R2lo : P2 := regionY (7 / 20) (13 / 20) (q4Gk PwB (1 / piHi) (1 / piHi ^ 2))
/-- `G` on `B ∈ [7/20, 1]` with `P = P_w(1−B)`, at `κ₁ = 1/π_lo`, `κ₂ = 1/π_hi²`. -/
def q4R2hi : P2 := regionY (7 / 20) (13 / 20) (q4Gk PwB (1 / piLo) (1 / piHi ^ 2))

/-- The test that `denL P > 0` and that `denL P · P` has integer coefficients, namely `Z`. -/
def q4data (P : P2) (Z :
    List (List ℤ)) : Bool := decide (0 < denL P) && intOK (denL P) P && (toZ2 (denL P) P == Z)

/-- The test that `D · P` has integer coefficients, namely `Z`: `q4data` with the denominator `D`
given, so that it can be checked a few rows at a time. -/
def okD (D : ℕ) (P : P2) (Z : List (List ℤ)) : Bool := intOK D P && (toZ2 D P == Z)

theorem okD_append {D : ℕ} {P P' : P2} {Z Z' : List (List ℤ)} (h : okD D P Z = true)
    (h' : okD D P' Z' = true) : okD D (P ++ P') (Z ++ Z') = true := by
  unfold okD intOK toZ2 at *
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_append, List.map_append] at *
  exact ⟨⟨h.1, h'.1⟩, by rw [h.2, h'.2]⟩

/-- The rows from `a` on pass `okD` if the rows `a, …, b − 1` and the rows from `b` on do. -/
theorem okD_drop {D : ℕ} {P : P2} {Z : List (List ℤ)} (a n b : ℕ) (hb : a + n = b)
    (h : okD D ((P.drop a).take n) ((Z.drop a).take n) = true)
    (h' : okD D (P.drop b) (Z.drop b) = true) : okD D (P.drop a) (Z.drop a) = true := by
  subst hb
  rw [← List.take_append_drop n (P.drop a), ← List.take_append_drop n (Z.drop a)]
  rw [List.drop_drop, List.drop_drop] at *
  exact okD_append h h'

end D4Packing.Scalar
