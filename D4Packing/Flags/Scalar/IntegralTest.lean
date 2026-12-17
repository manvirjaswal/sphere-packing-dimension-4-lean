/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs

/-!
# Subdividing boxes for the integral test

Box coverage helpers for Appendix A.5. The computable integral test, including the
rounded coefficients and the subdivision checks, is in `D4Packing.StatementDefs`.
-/

namespace D4Packing.Scalar.Dep


/-! ## Integer polynomials -/

/-! ## The terms of the two integrands -/


/-! ## The integral test -/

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
