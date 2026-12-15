/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.PolyG
import D4Packing.Flags.Scalar.Ineq27FromF0001

/-!
# The polynomial of (2.6)

The polynomial of (2.6) of Appendix A.4, computed from the definitions. At `b = 0`, with
`s = T₄ − 1/2`, the sum `Σ_{n≤42} qHi n 𝔼 zⁿ` is a polynomial `G2` in `(T₅, s)`, and the difference
quotient of (2.6) involves `Gt = (G2(T₅, s) − G2(T₅, 0))/s`. After the substitution `T₄ = ξ/2`,
`T₅ = 2ξη/W` with `W = 4 + ξ` and `(ξ, η) ∈ [0, 1]²`, and multiplication by `(4−ξ)⁷ N W⁴²` with
`N = (2−ξ)(2−3T₅)(1+d−c)`, the left side of (2.6) minus its right side is at least the polynomial
`Q6` in `(ξ, η)`. Polynomials in two variables are lists of rows (`P2`): `G2` has rows the powers of
`T₅`, each a polynomial in `s`; `Q6` has rows the powers of `ξ`, each a polynomial in `η`.
-/

namespace D4Packing.Scalar

open D4Packing.CellBounds D4Packing.PackingBounds

/-- `Σ_{i ≤ k} f i` for polynomials in two variables. -/
def acc2 (f : ℕ → P2) : ℕ → P2
  | 0 => f 0
  | k + 1 => add2 (acc2 f k) (f (k + 1))

/-- `W(b, c) = m(b, c) Σ_{b+c ≤ n ≤ 42} qHi n C(n,c) C(n−c,b) (2/3)^(n−c−b)` with
`m(b, c) = 𝔼 u^(2b) v^(2c)`: the coefficient of `(s − 1/6)ᵇ γᶜ` in `Σ_{n≤42} qHi n 𝔼 zⁿ`. -/
def Wt (b c : ℕ) : ℚ :=
  accS (fun n => if b + c ≤ n then
    qHi n * (n.choose c : ℚ) * ((n - c).choose b : ℚ) * (2 / 3) ^ (n - c - b) * momQ b c else 0) 42

/-- `U_c(s) = Σ_b W(b, c) (s − 1/6)ᵇ`, the coefficient of `γᶜ`. -/
def Uc (c : ℕ) : List ℚ := compQ [-1 / 6, 1] ((List.range (43 - c)).map (fun b => Wt b c))

/-- `γ = T₅ − 1/2 − s`, the coefficient of `v²` in `z` at `T₃ = 2/3`, `T₄ = 1/2 + s`. -/
def gamP : P2 := [[-1 / 2, -1], [1]]

/-- `Σ_c Aᶜ P_c` by Horner's rule, for polynomials `A`, `P_c` in two variables. -/
def hornG (A : P2) : List P2 → P2
  | [] => []
  | P :: L => add2 P (mul2 A (hornG A L))

/-- `G2(T₅, s) = Σ_c γᶜ U_c(s) = Σ_{n ≤ 42} qHi n 𝔼 zⁿ`, where `z = 2/3 + (s − 1/6)u² + γv²` is `z`
at `b = 0`, `T₄ = 1/2 + s`. -/
def G2 : P2 := hornG gamP ((List.range 43).map (fun c => liftY (Uc c)))

/-- The quotient `(G2(T₅, s) − G2(T₅, 0))/s`. -/
def GtFull : P2 := tailY G2
/-- `Gt`, the rows of `GtFull` up to `T₅⁴¹`; the later rows vanish (`gtRest`). -/
def Gt : P2 := GtFull.take 42

/-- The sum over the rows `b ≥ b₀` of `P`, row `b` a polynomial `g_b(s)`, of
`g_b(ξ/2 − 1/2) (2ξ)ᵇ W^(k−b) ηᵇ`: `W^k P` at `s = ξ/2 − 1/2`, `T₅ = 2ξη/W`. -/
def homAux (k : ℕ) : ℕ → P2 → P2
  | _, [] => []
  | b, r :: P => add2 (mul2
      (liftX (mulQ (mulQ (compQ [-1 / 2, 1 / 2] r) (powQ [0, 2] b)) (powQ [4, 1] (k - b))))
      (liftY (powQ [0, 1] b))) (homAux k (b + 1) P)

/-- `W⁴¹ Gt` at `s = ξ/2 − 1/2`, `T₅ = 2ξη/W`, as a polynomial in `(ξ, η)`. -/
def HomG : P2 := homAux 41 0 Gt

/-- `(4 − ξ)⁷`. -/
def K7 : P2 := liftX (powQ [4, -1] 7)
/-- `N W = 4W + (2ξ − 10) 2ξη`, from `N = (2−ξ)(2−3T₅)(1+d−c) = 4 + (2ξ − 10)T₅`. -/
def NWp : P2 := [[16], [4, -20], [0, 4]]
/-- `Wᵐ = (4 + ξ)ᵐ`. -/
def Wm (m : ℕ) : P2 := liftX (powQ [4, 1] m)

/-- `g(43)/8` with `g(n) = (2/3)ⁿ(3n² + 15n + 36)`, the bound of the terms with `n > 42`. -/
def epsQ : ℚ := (2 / 3) ^ 43 * 6228 / 8

/-- `(4 − ξ)⁷ C(c) = (4 − ξ)⁷ 𝓑_p(3ξ/(4 − ξ))`. -/
def BpQ : List ℚ :=
  accQ (fun i => smulQ ((Nat.choose 7 i : ℚ) * (pC.getD i 0 : ℚ) / 1000000)
    (mulQ (powQ [0, 3] i) (powQ [4, -4] (7 - i)))) 7

/-- `W⁶ H(d) = W⁶ 𝓑_r(5ξη/W)`, as `5T₅/2 = 5ξη/W`. -/
def HrQ : P2 :=
  acc2 (fun i => smul2 ((Nat.choose 6 i : ℚ) * (rH.getD i 0 : ℚ) / 1000000)
    (mul2 (pow2 [[], [0, 5]] i) (pow2 [[4], [1, -5]] (6 - i)))) 6

/-- The term `−((1−T₄)/2) Gt` of (2.6) times `(4−ξ)⁷ N W⁴²`. -/
def T1p : P2 := smul2 (-1 / 2) (mul2 (liftX [1, -1 / 2]) (mul2 K7 (mul2 NWp HomG)))
/-- The term `−g(43)/8` of (2.6) times `(4−ξ)⁷ N W⁴²`. -/
def T2p : P2 := smul2 (-epsQ) (mul2 K7 (mul2 NWp (Wm 41)))
/-- The term `T₄ C(c) = p₄(c) C(c)` of (2.6) times `(4−ξ)⁷ N W⁴²`. -/
def T3p : P2 := mul2 (liftX (mulQ [0, 1 / 2] BpQ)) (mul2 NWp (Wm 41))
/-- The term `−H(d)/(1+d−c)` of (2.6) times `(4−ξ)⁷ N W⁴²`, that is
`−(4−ξ)⁷ (2−ξ)(2−3T₅) W⁴² H(d)`. -/
def T4p : P2 := smul2 (-1) (mul2 HrQ (mul2 (liftX [2, -1]) (mul2 [[8], [2, -6]] (mul2 K7 (Wm 35)))))

/-- The polynomial of (2.6): a lower bound of its left side minus its right side, times
`(4−ξ)⁷ (2−ξ)(2−3T₅)(1+d−c)(4+ξ)⁴²`, in `(ξ, η) ∈ [0, 1]²`. -/
def Q6 : P2 := add2 (add2 T1p T2p) (add2 T3p T4p)

/-- The test that the rows of `GtFull` beyond `T₅⁴¹` vanish. -/
def GtRest : Bool := (GtFull.drop 42).all (List.all · (· == 0))

end D4Packing.Scalar
