/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Lean.Data.Json
import D4Packing.Capture.Names

/-!
# Decoding the file of a class A identity

A decoder of the JSON file of a class A identity of Proposition 5.3 into its rational parameters and
the terms of its quadratic `Q`: the names of the forms, their images under the stabiliser `G0` of
root `0` in `W(F₄)`, the expansion of each term over its orbit, the matrices `Z̃` from their upper
triangles, and the multiples of the relations. Rationals are read exactly from the strings `"p/q"`
of the file. This file uses core Lean only, so that it runs compiled.
-/

open Lean

namespace D4Packing.Capture.Files

/-- The parameters of a class A identity, as rationals. -/
structure RowPQ where
  /-- The radius `ρ`. -/
  rho : Rat
  /-- The lower end `α̲` of the cell. -/
  a_lo : Rat
  /-- The upper end `ᾱ` of the cell. -/
  a_hi : Rat
  /-- The lower bound on `t`. -/
  t_lo : Rat
  /-- The constant `D` of the partner forms. -/
  defect_max : Rat
  /-- The upper bound `S` on the sum over the opposite pairs. -/
  sigma_max : Rat
  /-- The constant `γ`. -/
  gamma : Rat
  /-- The shift `ŝ`. -/
  s : Rat
  deriving DecidableEq

/-- The terms of a class A identity, expanded over the orbits, with rational coefficients. -/
structure RowDataQ where
  /-- The products of forms `(A, B, M)`. -/
  prods : List (FName × FName × Rat)
  /-- The terms `(A, p, Z)`. -/
  zs : List (FName × (Fin 24 → Fin 24) × (Fin 24 → Fin 24 → Rat))
  /-- The Cauchy–Schwarz terms `(i, j, w)`. -/
  cs : List (Fin 24 × Fin 24 × Rat)
  /-- The multiples `(i, j, μ)` of the relations. -/
  links : List (Fin 24 × Fin 24 × Rat)

end D4Packing.Capture.Files
