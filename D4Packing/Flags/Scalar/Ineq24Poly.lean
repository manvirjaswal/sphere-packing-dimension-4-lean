/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq26Poly
import D4Packing.Flags.Scalar.LemmaA2Defs

/-!
# The polynomial of (2.4)

For `0 < a < 1` put `B = 1 − a` and write `z = 2Bξ/(2+B)` with `0 ≤ ξ ≤ 1`, which covers the range
(A.1) of `z`. The polynomial `G(ξ, B) = −ε₂(1−B)(2+B)^ν + Σ_{j≤ν} (2ξ)ʲ (2+B)^(ν−j) gⱼ(B)`, where
`gⱼ(B) = Zⱼ (B²P − Bʲ) + Bʲ Σ_{i=1}^{ν−j} α_ij (1 − Bⁱ)`, `ν = 42` and `P = P_w(1−B)` or `P = 0`, is
`(2+B)^ν` times a lower bound, at a fixed value of `z`, of the integrand of
`F(a,b,c,d) − F(0,b,c,d)`, found as in the proof of Lemma A.4. It is computed here from the
definitions, with rows the powers of `ξ` and entries polynomials in `B`, as
`G = q4G0 + κ₁ q4G1 + κ₂ q4G2` with `κ₁ = 1/π`, `κ₂ = 1/π²`.
-/

namespace D4Packing.Scalar

/-- The binomial coefficient `C(n, k)` by the product formula, which reduces fast in the kernel. -/
def binN (n k : ℕ) : ℕ := (List.range k).foldl (fun acc i => acc * (n - i) / (i + 1)) 1

theorem binN_eq (n : ℕ) : ∀ k : ℕ, binN n k = n.choose k
  | 0 => by simp [binN]
  | k + 1 => by
    have ih := binN_eq n k
    unfold binN at ih ⊢
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k)]

/-- The integral `I_ij = ∫₀¹ λ^(2+2j) (1−λ²)^i dλ = Σ_{m≤i} C(i,m) (−1)^m / (2j+2m+3)` of `α_ij`. -/
def Iq (i j : ℕ) : ℚ := accS (fun m => (binN i m : ℚ) * (-1) ^ m / (2 * j + 2 * m + 3)) i

/-- `(i+j+1) C(i+j,i) 2^(−i−j−2) I_ij`, the coefficient `α_ij` of (A.2) divided by `6A/π²`. -/
def alphaQ (i j : ℕ) : ℚ := ((i + j + 1 : ℕ) : ℚ) * (binN (i + j) i : ℚ) / 2 ^ (i + j + 2) * Iq i j

/-- `ε₂ = 4(ν+2)(2/3)^(ν+1) / (6(1 − (2/3)(ν+3)/(ν+2)))` of Appendix A.1, at `ν = 42`. -/
def eps2Q : ℚ := 4 * 44 * (2 / 3) ^ 43 / (6 * (1 - 2 / 3 * (45 / 44)))

/-- `2ʲ (2+B)^(42−j)`, as a polynomial in `B`. -/
def rowBase (j : ℕ) : List ℚ := smulQ (2 ^ j) (powQ [2, 1] (42 - j))

/-- The coefficient of `κ₁ ξʲ` in `G`: `((A−8)/8) cⱼ 2ʲ (2+B)^(42−j) (B²P − Bʲ)`. -/
def g1row (P : List ℚ) (j : ℕ) : List ℚ :=
  smulQ ((1179 / 100 - 8) / 8 * cQ j) (mulQ (rowBase j)
      (addQ (mulQ [0, 0, 1] P) (smulQ (-1) (powQ [0, 1] j))))

/-- The coefficient of `κ₂ ξʲ` in `G`: `6A · 2ʲ (2+B)^(42−j) Bʲ Σ_{i=1}^{42−j} α'_ij (1 − Bⁱ)`,
where `α'_ij = π² α_ij/(6A)`. -/
def g2row (j : ℕ) : List ℚ :=
  smulQ (6 * (1179 / 100)) (mulQ (rowBase j) (mulQ (powQ [0, 1] j)
    (accQ (fun i =>
        if 1 ≤ i then smulQ (alphaQ i j) (addQ [1] (smulQ (-1) (powQ [0, 1] i))) else [])
        (42 - j))))

/-- The part of `G` with the factor `κ₁`, rows `j ≤ 42`. -/
def q4G1 (P : List ℚ) : P2 := (List.range 43).map (g1row P)
/-- The part of `G` with the factor `κ₂`, rows `j ≤ 42`. -/
def q4G2 : P2 := (List.range 43).map g2row
/-- The part of `G` without `π`: `−ε₂(1−B)(2+B)^42`, in the row of `ξ⁰`. -/
def q4G0 : P2 := [smulQ (-eps2Q) (mulQ [1, -1] (powQ [2, 1] 42))]

/-- `P_w(1 − B)`, as a polynomial in `B`. -/
def PwB : List ℚ := compQ [1, -1] pwLit

/-- `G = q4G0 + κ₁ q4G1 + κ₂ q4G2` at given values `k1`, `k2` of `κ₁`, `κ₂`. -/
def q4Gk (P : List ℚ) (k1 k2 : ℚ) : P2 := add2 q4G0 (add2 (smul2 k1 (q4G1 P)) (smul2 k2 q4G2))

/-- `G` with `B = b0 + l t` substituted, as a polynomial in `(ξ, t)`. -/
def regionY (b0 l : ℚ) (G : P2) : P2 := G.map (compQ [b0, l])

end D4Packing.Scalar
