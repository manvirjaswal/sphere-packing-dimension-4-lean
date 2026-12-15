/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib

/-!
# The test of (2.4) and (2.5) in computable form

The integral test of Appendix A.5 for the two integrands of Appendix A.3, at order `N` (`ν = 42`
in the use): the coefficients of `R_*` and of `J_*` rounded to multiples of `10⁻²²` in the safe
direction (Appendix A.5), the lists of terms of the two integrands, the tensor of their Bernstein
coefficients in `(η, ξ, B)`, and the test of a box with its subdivision, alternately in `B` and in
`ξ`. Everything is computable (`ℤ`, `ℚ`, lists); a polynomial in one variable is the list of its
coefficients, lowest degree first.
-/

namespace D4Packing.Scalar.Dep

/-! ## Numbers -/

/-- The scale `10²²`: every coefficient is rounded to a multiple of `10⁻²²` (Appendix A.5). -/
def Sc : ℤ := 10 ^ 22
/-- The scale `10⁶` of the coefficient vectors of `𝓑_𝐠`. -/
def Dm : ℤ := 10 ^ 6
/-- `π₋ = 3141592653589793238462643383279/10³⁰ < π` (Appendix A.5). -/
def pi0 : ℚ := 3141592653589793238462643383279 / 10 ^ 30
/-- `π₊ = π₋ + 10⁻³⁰ > π` (Appendix A.5). -/
def pi1 : ℚ := pi0 + 1 / 10 ^ 30
/-- `A = 1179/100`. -/
def A45 : ℚ := 1179 / 100
/-- The coefficient vector `co` of `P_w` (Appendix A.2). -/
def co45 : List ℤ := [1000000, 954024, 911474, 902793, 584468, 1520818, 723031, -6547590,
    31214065, -77538076,
  144779104, -206270905, 230724510, -205849328, 128801311, -59777808]
/-- The coefficient vector `𝐩` of `C(b)` (Section 2.4). -/
def C45 : List ℤ := [100, 42530, 64312, 66830, 80605, 80605, 80605, 80605]

/-- `⌊10²² q⌋`, the rounding down to a multiple of `10⁻²²`, scaled by `10²²`. -/
def lowerZ (q : ℚ) : ℤ := ⌊q * Sc⌋
/-- `⌈10²² q⌉`, the rounding up to a multiple of `10⁻²²`, scaled by `10²²`. -/
def upperZ (q : ℚ) : ℤ := -lowerZ (-q)

/-- The binomial coefficient by the product formula (equal to `Nat.choose`, `bin_choose`); this form
reduces fast in the kernel. -/
def bin (n k : ℕ) : ℕ := (List.range k).foldl (fun acc i => acc * (n - i) / (i + 1)) 1

/-- `∫₀¹ λ^(2+2j) (1−λ²)ⁱ dλ`, from its value `1/(2j+3)` at `i = 0` and the ratios
`2i/(2i+2j+3)` (Appendix A.1). -/
def angV (i j : ℕ) : ℚ :=
  (List.range i).foldl (fun v k =>
      v * (2 * ((k : ℚ) + 1)) / (3 + 2 * j + 2 * ((k : ℚ) + 1))) (1 / (3 + 2 * j))

/-- `α_ij` of (A.2) with `π` replaced by `pi`:
`(3A/(2 pi²)) (i+j+1) C(i+j,i) 2^(−i−j) ∫₀¹ λ^(2+2j)(1−λ²)ⁱ dλ`. -/
def angular (i j : ℕ) (pi : ℚ) : ℚ :=
  3 / 2 * A45 * angV i j * (i + j + 1) * (bin (i + j) i) / 2 ^ (i + j) / pi ^ 2

/-- `Z_j` of (A.2) with `π` replaced by `pi`: `((A−8)/(8 pi)) (2j+1) C(2j,j)/4ʲ`. -/
def cap (j : ℕ) (pi : ℚ) : ℚ := (A45 - 8) * ((2 * j + 1) * (bin (2 * j) j) / 4 ^ j) / (8 * pi)

/-! ## Integer polynomials -/

/-- The sum of two polynomials. -/
def padd : List ℤ → List ℤ → List ℤ
  | [], m => m
  | l, [] => l
  | a :: l, b :: m => (a + b) :: padd l m

/-- A polynomial multiplied by the integer `c`. -/
def psmul (c : ℤ) (l : List ℤ) : List ℤ := l.map (c * ·)

/-- The product of two polynomials. -/
def pmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: l, m => padd (psmul a m) (0 :: pmul l m)

/-- The `n`-th power of a polynomial. -/
def ppow (l : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => pmul (ppow l n) l

/-- The polynomial `X`. -/
def pX : List ℤ := [0, 1]
/-- The constant polynomial `c`. -/
def pC (c : ℤ) : List ℤ := [c]
/-- The monomial `Xᵏ`. -/
def pmon (k : ℕ) : List ℤ := List.replicate k 0 ++ [1]

/-- The coefficient of `Xᵏ`, zero beyond the list. -/
def coef (l : List ℤ) (k : ℕ) : ℤ := l.getD k 0

/-- Exact division by `1 − X` of a polynomial vanishing at `1`: the quotient's coefficients are the
prefix sums (`evZ_divOneSubX`). -/
def divOneSubX (l : List ℤ) : List ℤ :=
  ((List.range (l.length - 1)).map fun k => ((List.range (k + 1)).map (coef l)).sum)

/-- `Σᵢ csᵢ C(n,i) xⁱ (y − x)ⁿ⁻ⁱ` for polynomials `x`, `y`, where `n + 1` is the length of `cs`. -/
def series (cs : List ℤ) (x y : List ℤ) : List ℤ :=
  let n := cs.length - 1
  ((List.range cs.length).map fun i =>
    psmul (coef cs i * (bin n i : ℤ))
        (pmul (ppow x i) (ppow (padd y (psmul (-1) x)) (n - i)))).foldl padd []

/-- `Σᵢ coᵢ C(15,i) (1−B)ⁱ B¹⁵⁻ⁱ = 10⁶ P_w(1 − B)`, as a polynomial in `B`. -/
def pwB : List ℤ := series co45 (padd (pC 1) (psmul (-1) pX)) (pC 1)

/-! ## The terms of the two integrands -/

/-- `2/3`, the bound `T₃ ≤ 2/3` of (A.1). -/
def T23 : ℚ := 2 / 3

/-- The radial part of the coefficient of `S_j(r)` in `R_*` (Appendix A.3), scaled by `10²²` and
rounded down: `Z_j (B² P_w(1−B) − Bʲ)/(1−B)`, less `ε₂` for `j = 0`, as a polynomial in `B`. -/
def radial (N j : ℕ) : List ℤ :=
  let num := padd (pmul (pmon 2) pwB) (psmul (-(co45.headD 0)) (pmon j))
  let f := divOneSubX num
  let z := f.map fun b => lowerZ ((b : ℚ) / (co45.headD 0) * cap j (if 0 ≤ b then pi1 else pi0))
  if j = 0 then
    let loss : ℚ := 4 * ((N : ℚ) + 2) / 6 * T23 ^ (N + 1) / (1 - T23 * ((N : ℚ) + 3) /
        ((N : ℚ) + 2))
    padd z (pC (-(upperZ loss)))
  else z

/-- An upper bound for `q_j⁺ = Z_j − Σ_{i ≤ N−j} α_ij` of Lemma A.1, with `π₋` in `Z_j` and `π₊` in
the `α_ij`. -/
def qplus (N j : ℕ) : ℚ := cap j pi0 - ((List.range (N + 1 - j)).map fun i => angular i j pi1).sum

/-- `ε₁` of Appendix A.1 at `ν = N`. -/
def eps1 (N : ℕ) : ℚ :=
  ((N : ℚ) + 1) * ((N : ℚ) + 2) / 6 * T23 ^ (N + 1) / (1 - T23 * ((N : ℚ) + 3) / ((N : ℚ) + 1))

/-- The bracket of the term `j` of `R_*` (Appendix A.3), scaled by `10²²`, rounded down and divided
by `j + 1` with rounding down, as a polynomial in `B`. -/
def Rj (N j : ℕ) : List ℤ :=
  let R := ((List.range (N - j)).map fun i' =>
    let i := i' + 1
    psmul (lowerZ (angular i j pi1)) (pmul (pmon j) (List.replicate i 1))).foldl padd (radial N j)
  R.map fun c => Int.fdiv c ((j : ℤ) + 1)

/-- A term `(m, x, p)`, standing for `S_m(r) ξˣ p(B)` with `S_m(r) = 1 + r + ⋯ + rᵐ`. -/
abbrev Term := ℕ × ℕ × List ℤ

/-- The polynomial `2 + X`. -/
def two_plus_X : List ℤ := [2, 1]

/-- The inner sum `Σ_{i=j+1}^{N} q_i⁺ (2/3)^(i−1−j)/(i+1)` of `J_*` (Appendix A.3). -/
def betaJ (N j : ℕ) : ℚ :=
  ((List.range (N - j)).map fun i' => let i :=
      j + 1 + i'; qplus N i * T23 ^ (i - 1 - j) / ((i : ℚ) + 1)).sum

/-- The terms of `(2−T₃) p₃(b)(1+b−a) R_* + (2−T₃) J_*` (Appendix A.3), multiplied by
`10²² (2+B)^(N+2)`, with `(2−T₃) p₃(b)(1+b−a) = (1+B)T₃ − ½(3+B)T₃²` and `T₃ = 2Bξ/(2+B)`; the
factor `(2+B+Bξ)^N` is applied by `convert`. -/
def termsBJ (N : ℕ) : List Term :=
  let L := N + 2
  let perJ := (List.range (N + 1)).flatMap fun j =>
    let R := Rj N j
    let t1 : Term := (j, j + 1,
        pmul (pmul (pmul R [1, 1]) (pmon 1)) (psmul (2 ^ (j + 1)) (ppow two_plus_X (L - j - 1))))
    let t2 : Term := (j, j + 2,
        pmul (pmul (pmul R [-3, -1]) (pmon 2)) (psmul (2 ^ (j + 1)) (ppow two_plus_X (L - j - 2))))
    let tb : List Term := if j < N then
        let u := upperZ (betaJ N j / 3)
        [(0, 4), (1, -4), (2, 1)].map fun (kd : ℕ × ℤ) =>
          (j, j + kd.1,
              psmul (-u * kd.2) (pmul (ppow [0, 2] (j + kd.1)) (ppow two_plus_X (L - j - kd.1))))
      else []
    t1 :: t2 :: tb
  let e := eps1 N
  perJ ++ [(0, 0, psmul (-(upperZ (2 * e))) (ppow two_plus_X L)),
           (0, 1, psmul (-(upperZ (-e))) (pmul [0, 2] (ppow two_plus_X (L - 1))))]

/-- The terms of the second integrand of Appendix A.3,
`(2−T₃) p₃(b)(1+b−a) R_* + (2−T₃)(J_* − C(b))` with `C(b) = 𝓑_𝐩(3T₃/2)`, multiplied by
`10²² (2+B)^(N+2)`; the factor `(2+B+Bξ)^N` is applied by `convert`. -/
def termsB (N : ℕ) : List Term :=
  let m := C45.length - 1
  let p := pmul (psmul (Sc / (Dm * 2 ^ m)) (series C45 (psmul 3 pX) (pC 2))) [2, -1]
  termsBJ N ++ (List.range p.length).map fun k =>
    (0, k, psmul (-(coef p k)) (pmul (ppow [0, 2] k) (ppow two_plus_X (N + 2 - k))))

/-! ## Bernstein coefficients in `(η, ξ, B)` -/

/-- The coefficients in the basis `tⁱ(1−t)ⁿ⁻ⁱ` of a polynomial of degree at most `n`, given by its
monomial coefficients (`change_eval`). -/
def change (n : ℕ) (v : List ℤ) : List ℤ :=
  (List.range (n + 1)).map fun i =>
    ((List.range (i + 1)).map fun j => (bin (n - j) (i - j) : ℤ) * coef v j).sum

/-- A matrix as a list of rows. -/
abbrev Mat := List (List ℤ)

/-- The transpose of a matrix, with `ncols` columns and missing entries read as zero. -/
def transpose (M : Mat) (ncols : ℕ) : Mat := (List.range ncols).map fun j => M.map fun r => coef r j

/-- The Bernstein coefficients in `(η, ξ, B)`, of degrees `(N, 2N+2, 3N+4)`, of
`(2+B+Bξ)^N Σ S_m(r) ξˣ p(B)` over the terms `(m, x, p)` of `t`, where `r = η(2+B)/(2+B+Bξ)`.
Row `i` holds the coefficients of `ηⁱ(1−η)ᴺ⁻ⁱ`, a flattened `(2N+3) × (3N+5)` matrix in `(ξ, B)`;
all bases are unnormalized. -/
def convert (t : List Term) (N : ℕ) : Mat :=
  let dx := 2 * N + 2
  let db := 3 * N + 4
  let extra := (List.range (N + 1)).map fun l => pmul (pmon l) (ppow two_plus_X (N - l))
  -- the coefficient of `ηᵏ`, from `rᵏ (2+B+Bξ)^N = ηᵏ (2+B)ᵏ (2+B+Bξ)^(N−k)`
  let rowFor : ℕ → List ℤ := fun k =>
    let base : ℕ → List ℤ := fun x =>
      ((t.filter fun tm => decide (k ≤ tm.1) && tm.2.1 == x).map fun tm => tm.2.2).foldl padd []
    let columns : List (List ℤ) := (List.range (dx + 1)).map fun xc =>
      ((List.range (N - k + 1)).flatMap fun l =>
        if l ≤ xc ∧ xc - l ≤ N + 2 then
          [psmul (bin (N - k) l : ℤ) (pmul (extra.getD l []) (base (xc - l)))]
        else []).foldl padd []
    -- to the Bernstein bases in `B` (entries) and in `ξ` (columns)
    let colsB := columns.map (change db)
    let W := transpose (transpose colsB (db + 1) |>.map (change dx)) (dx + 1)
    W.flatten
  let rows := (List.range (N + 1)).map rowFor
  -- to the Bernstein basis in `η`, across rows
  let width := (dx + 1) * (db + 1)
  let cols := transpose rows width
  transpose (cols.map (change N)) (N + 1)

/-! ## The integral test -/

/-- For `θ = p/q` in lowest terms and `M = lcm(1, 3, …, 2n+1)`, entry `j` is
`M qⁿ C(n,j) ∫₀¹ (1−θω²)ʲ (θω²)ⁿ⁻ʲ dω` (`weight_eq`), as in the display of Appendix A.5. -/
def weight (n : ℕ) (θ : ℚ) : List ℤ :=
  let p := θ.num
  let q : ℤ := θ.den
  let d : ℕ := (List.range (n + 1)).foldl (fun a k => Nat.lcm a (2 * k + 1)) 1
  (List.range (n + 1)).map fun j =>
    (bin n j : ℤ) * ((List.range (j + 1)).map fun i =>
      (-1) ^ i * (bin j i : ℤ) * p ^ (n - j + i) * q ^ (j - i) *
          ((d / (2 * (n - j + i) + 1) : ℕ) : ℤ)).sum

/-- `Σⱼ bⱼ (weight n θ)ⱼ` with the running minima `bⱼ = min_{i ≤ j} i!(n−i)! vᵢ`, which is
`M qⁿ ∫₀¹ g_*(1 − θω²) dω` in the notation of Appendix A.5. -/
def bound (v : List ℤ) (θ : ℚ) : ℤ :=
  let n := v.length - 1
  let w := weight n θ
  let step := fun (acc : ℤ × ℤ) (jv : ℕ × ℤ) =>
    let z := min acc.1 (jv.2 * (Nat.factorial jv.1 : ℤ) * (Nat.factorial (n - jv.1) : ℤ))
    (z, acc.2 + z * coef w jv.1)
  ((List.range v.length).zip v).foldl step (coef v 0 * (Nat.factorial n : ℤ), 0) |>.2

/-- The left de Casteljau half: for `p` with coefficients `v` in the basis `tⁱ(1−t)ⁿ⁻ⁱ`, the
coefficients of `2ⁿ p(s/2)`, namely `Σ_{i ≤ j} 2^(n−j) C(n−i, j−i) vᵢ`. -/
def halfL (v : List ℤ) : List ℤ :=
  let n := v.length - 1
  (List.range (n + 1)).map fun j =>
    ((List.range (j + 1)).map fun i => 2 ^ (n - j) * (bin (n - i) (j - i) : ℤ) * coef v i).sum

/-- The right de Casteljau half: the coefficients of `2ⁿ p((1+s)/2)`. -/
def halfR (v : List ℤ) : List ℤ := (halfL v.reverse).reverse

/-- Halves a tensor in `B` (`axis = true`) or in `ξ` (`axis = false`), keeping the left half
(`side = false`) or the right half, rescaled to `[0, 1]`. -/
def splitT (U : Mat) (n r : ℕ) (axis : Bool) (side : Bool) : Mat :=
  U.map fun row =>
    let V : Mat := (List.range (n + 1)).map fun k => (row.drop (k * (r + 1))).take (r + 1)
    let h := if side then halfR else halfL
    let W : Mat := if axis then V.map h else transpose ((transpose V (r + 1)).map h) (n + 1)
    W.flatten

/-- `ϑ = Bξ/(2 + B + 2Bξ)` of Appendix A.3, at `ξ = x`. -/
def thetaOf (x B : ℚ) : ℚ := B * x / (2 + B + 2 * B * x)

/-- The test of one box with lower corner `(ξ, B) = (x, B)` and sides `dx`, `dB`: the number of
pairs of Bernstein indices whose coefficient fails the integral test at `ϑ₀`, or `none` if a pair
at a corner of the box fails it also at the `ϑ` of that corner. -/
def boxMissed (U : Mat) (n r : ℕ) (x B dx dB : ℚ) : Option ℕ :=
  let θ := thetaOf x B
  let ncol := (n + 1) * (r + 1)
  (List.range ncol).foldl (fun acc j =>
    acc.bind fun miss =>
      let m := U.map fun row => coef row j
      if m.all (0 ≤ ·) then some miss
      else if 0 ≤ bound m θ then some miss
      else
        let k := j / (r + 1)
        let l := j % (r + 1)
        if (k = 0 ∨ k = n) ∧ (l = 0 ∨ l = r) then
          let a := x + (if k = n then dx else 0)
          let b := B + (if l = r then dB else 0)
          if 0 ≤ bound m (thetaOf a b) then some (miss + 1) else none
        else some (miss + 1)) (some 0)

/-- The subdivision of Appendix A.5: `some (leaves, depth)` if every box passes, a failing box being
halved in `B` at even depth and in `ξ` at odd depth; `none` if a corner fails or depth `12` is
reached. -/
def boxes (n r : ℕ) : ℕ → Mat → ℕ → ℚ → ℚ → ℚ → ℚ → Option (ℕ × ℕ)
  | 0, _, _, _, _, _, _ => none
  | fuel + 1, U, plen, x, B, dx, dB =>
    match boxMissed U n r x B dx dB with
    | none => none
    | some 0 => some (1, plen)
    | some _ =>
      if 12 ≤ plen then none
      else
        let axisB : Bool := plen % 2 == 0
        let dx' := if axisB then dx else dx / 2
        let dB' := if axisB then dB / 2 else dB
        let k0 := boxes n r fuel (splitT U n r axisB false) (plen + 1) x B dx' dB'
        let k1 := boxes n r fuel (splitT U n r axisB true) (plen + 1)
          (if axisB then x else x + dx') (if axisB then B + dB' else B) dx' dB'
        match k0, k1 with
        | some (a, d), some (b, e) => some (a + b, max d e)
        | _, _ => none

end D4Packing.Scalar.Dep
