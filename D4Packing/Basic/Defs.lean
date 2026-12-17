/-
Copyright (c) 2024 Sidharth Hariharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sidharth Hariharan, Gareth Ma
-/
import D4Packing.StatementDefs

/-!
# The periodic sphere packing constant

The supremum of the densities of periodic sphere packings, from Sphere-Packing-Lean
(commit `9cc76ab7daf2fb673bdd8b27802f570042aaa890`,
`SpherePacking/Basic/SpherePacking.lean`, lines 243–251). The packing and density
definitions are in `D4Packing.StatementDefs`.
-/

open BigOperators MeasureTheory Metric
open scoped ENNReal
open BigOperators Pointwise Filter Module

noncomputable section Density

/-- The `PeriodicSpherePackingConstant` in dimension d is the supremum of the density of all
periodic packings. -/
def PeriodicSpherePackingConstant (d : ℕ) : ℝ≥0∞ :=
  ⨆ S : PeriodicSpherePacking d, S.density


end Density

