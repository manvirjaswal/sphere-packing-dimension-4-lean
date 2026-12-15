/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib

/-!
# The Tammes values for 7 and 8 points

The statement `TammesValues`: two published values of the Tammes problem on `S²`, used by the counts
of Section C.3. They are not proved here; Lemmas C.4 and C.5 take them as a hypothesis.
-/

namespace D4Packing.Radial

/-- The Tammes values of Section C.3, from K. Schütte and B. L. van der Waerden, Math. Ann. 123
(1951), 96–124, §§7–8 and 11: among any `7` points of `S²` two have cosine at least `θ₆ = 0.210`,
and among any `8` points two have cosine at least `θ₇ = 0.2612` (the optimal values `0.21013…` and
`(2√2 − 1)/7 = 0.261203…` rounded down; `S²` is the unit sphere of `EuclideanSpace ℝ (Fin 3)`, and
two points are two distinct indices). -/
def TammesValues : Prop :=
  (∀ p : Fin 7 → EuclideanSpace ℝ (Fin 3), (∀ i, ‖p i‖ = 1) →
      ∃ i j, i ≠ j ∧ (0.210 : ℝ) ≤ inner ℝ (p i) (p j)) ∧
  (∀ p : Fin 8 → EuclideanSpace ℝ (Fin 3), (∀ i, ‖p i‖ = 1) →
      ∃ i j, i ≠ j ∧ (0.2612 : ℝ) ≤ inner ℝ (p i) (p j))

end D4Packing.Radial
