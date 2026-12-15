/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Basic.Defs

/-!
# The statement of Theorem 1.1

The paper (§1): "A packing of unit balls in R⁴ is given by its set of centers, a set X ⊂ R⁴ with |x
− y| ≥ 2 for all distinct x, y ∈ X, and its upper density is limsup_{R→∞} vol(B(0,R) ∩ ⋃_{x∈X}
B(x,1)) / vol B(0,R)." Theorem 1.1: "Every packing of unit balls in R⁴ has upper density at most
π²/16, and the lattice packing √2D₄ attains this bound."

With the definitions copied from Sphere-Packing-Lean (`D4Packing/Basic/Defs.lean`), a packing of
unit balls is a `SpherePacking 4` with `separation = 2`: its balls have radius `separation / 2 = 1`,
and `density` is the limsup above, taken with open balls (which changes no volume).
-/

open Real

namespace D4Packing

/-- The point set `√2 D₄ = {√2 v : v ∈ ℤ⁴, v₁ + v₂ + v₃ + v₄ even}` in `EuclideanSpace ℝ (Fin 4)`.
-/
noncomputable def D4set : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | ∃ v ∈ Submodule.evenLattice ℝ 4, x = √2 • (WithLp.equiv 2 (Fin 4 → ℝ)).symm v}

/-- The bound of Theorem 1.1: every packing of unit balls in `ℝ⁴` has density at most `π²/16`. -/
def DensityBound : Prop :=
  ∀ S : SpherePacking 4, S.separation = 2 → S.density ≤ ENNReal.ofReal (π ^ 2 / 16)

/-- The attainment in Theorem 1.1: the packing with centers `√2 D₄` and separation `2` has density
`π²/16`. -/
def DensityAttained : Prop :=
  ∃ S : SpherePacking 4, S.centers = D4set ∧ S.separation = 2 ∧
    S.density = ENNReal.ofReal (π ^ 2 / 16)

end D4Packing
