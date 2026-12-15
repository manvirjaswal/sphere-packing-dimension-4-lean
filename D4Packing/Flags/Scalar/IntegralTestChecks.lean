/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.IntegralTest

/-!
# The test of (2.4) and (2.5) with its consistency checks

The functions of `IntegralTest` together with the consistency checks made along the computation, so
that `ineq25Test` holds only if every check passes: the terms with `m ≤ N` have `ξ` powers at most
`N + 2` and every column built by `convert` has degree at most `3N + 4` in `B`; the integrals of the
Bernstein basis computed by `weight` are nonnegative and sum to `qⁿ d`; every row of the tensor has
length `(n+1)(r+1)`. `Ineq25Check` is `ineq25Test 42`.
-/

namespace D4Packing.Scalar.Dep

/-- The checks on `convert`: the terms with `m ≤ N` have `ξ` power at most `N + 2`, and for each `k`
every column of the coefficient of `ηᵏ` has degree at most `3N + 4` in `B`. -/
def convertOK (t : List Term) (N : ℕ) : Bool :=
  let dx := 2 * N + 2
  let db := 3 * N + 4
  let extra := (List.range (N + 1)).map fun l => pmul (pmon l) (ppow two_plus_X (N - l))
  let colsOK : ℕ → Bool := fun k =>
    let base : ℕ → List ℤ := fun x =>
      ((t.filter fun tm => decide (k ≤ tm.1) && tm.2.1 == x).map fun tm => tm.2.2).foldl padd []
    let columns : List (List ℤ) := (List.range (dx + 1)).map fun xc =>
      ((List.range (N - k + 1)).flatMap fun l =>
        if l ≤ xc ∧ xc - l ≤ N + 2 then
          [psmul (bin (N - k) l : ℤ) (pmul (extra.getD l []) (base (xc - l)))]
        else []).foldl padd []
    columns.all fun c => (c.drop (db + 1)).all (· == 0)
  (t.all fun tm => decide (tm.1 ≤ N) → decide (tm.2.1 ≤ N + 2)) && (List.range (N + 1)).all colsOK

/-- The check on `weight n θ`: the integrals `outⱼ` of the basis are nonnegative and
`Σⱼ C(n,j) outⱼ = qⁿ d`, with `θ = p/q` and `d = lcm(1, 3, …, 2n+1)`. -/
def weightOK (n : ℕ) (θ : ℚ) : Bool :=
  let p := θ.num
  let q : ℤ := θ.den
  let d : ℕ := (List.range (n + 1)).foldl (fun a k => Nat.lcm a (2 * k + 1)) 1
  let out := (List.range (n + 1)).map fun j =>
    ((List.range (j + 1)).map fun i =>
      (-1) ^ i * (bin j i : ℤ) * p ^ (n - j + i) * q ^ (j - i) *
          ((d / (2 * (n - j + i) + 1) : ℕ) : ℤ)).sum
  out.all (0 ≤ ·) && (((List.range (n + 1)).map fun j =>
      (bin n j : ℤ) * coef out j).sum == q ^ n * d)

/-- `bound m θ`, provided that `weightOK` holds. -/
def boundC (m : List ℤ) (θ :
    ℚ) : Option ℤ := if weightOK (m.length - 1) θ then some (bound m θ) else none

/-- `boxMissed` with the check `weightOK` wherever `bound` is used. -/
def boxMissedC (U : Mat) (n r : ℕ) (x B dx dB : ℚ) : Option ℕ :=
  let θ := thetaOf x B
  let ncol := (n + 1) * (r + 1)
  (List.range ncol).foldl (fun acc j =>
    acc.bind fun miss =>
      let m := U.map fun row => coef row j
      if m.all (0 ≤ ·) then some miss
      else (boundC m θ).bind fun v =>
        if 0 ≤ v then some miss
        else
          let k := j / (r + 1)
          let l := j % (r + 1)
          if (k = 0 ∨ k = n) ∧ (l = 0 ∨ l = r) then
            let a := x + (if k = n then dx else 0)
            let b := B + (if l = r then dB else 0)
            (boundC m (thetaOf a b)).bind fun w => if 0 ≤ w then some (miss + 1) else none
          else some (miss + 1)) (some 0)

/-- `boxes` with its checks: the length of the rows, `weightOK`, the corners and the depth. -/
def boxesC (n r : ℕ) : ℕ → Mat → ℕ → ℚ → ℚ → ℚ → ℚ → Option (ℕ × ℕ)
  | 0, _, _, _, _, _, _ => none
  | fuel + 1, U, plen, x, B, dx, dB =>
    if !(U.all fun row => row.length == (n + 1) * (r + 1)) then none else
    match boxMissedC U n r x B dx dB with
    | none => none
    | some 0 => some (1, plen)
    | some _ =>
      if 12 ≤ plen then none
      else
        let axisB : Bool := plen % 2 == 0
        let dx' := if axisB then dx else dx / 2
        let dB' := if axisB then dB / 2 else dB
        let k0 := boxesC n r fuel (splitT U n r axisB false) (plen + 1) x B dx' dB'
        let k1 := boxesC n r fuel (splitT U n r axisB true) (plen + 1)
          (if axisB then x else x + dx') (if axisB then B + dB' else B) dx' dB'
        match k0, k1 with
        | some (a, d), some (b, e) => some (a + b, max d e)
        | _, _ => none

/-- The test of (2.5) at order `N` with its checks: `convertOK` holds and the subdivision passes. -/
def ineq25Test (N : ℕ) : Bool :=
  convertOK (termsB N) N && (boxesC (2 * N + 2) (3 * N + 4) 13 (convert (termsB N) N) 0 0 0 1
      1).isSome

end D4Packing.Scalar.Dep
