/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Engine.Radial.Contraction
import D4Packing.Rigidity.Euclid
import D4Packing.Rigidity.Inputs

/-!
# Lemma 5.9 for coordinate vectors

Lemma 5.9 (polar contraction, proved in Section D.7) in the form `LemContraction`, from
`D4Packing.Radial.lem_contraction`. Only the language changes: `D4Packing.Radial.lem_contraction`
is stated for points of `EuclideanSpace ℝ (Fin d)` with `ℓ(x, y) = arccos ⟪x, y⟫`, and
`LemContraction` for coordinate vectors `Fin d → ℝ` with the dot product. A coordinate vector
`y i` is sent to the point `toLp 2 (y i)`, whose inner products are the dot products (`inner_eq`),
and the moved points are read back in coordinates.
-/

open Matrix Finset Real
open scoped RealInnerProductSpace

namespace D4Packing.Rigidity

/-- **Lemma 5.9**, in the form `LemContraction`. -/
theorem lem_contraction : LemContraction := by
  intro d n hd y hy hinj z hz
  have hYn : ∀ i, ‖(WithLp.toLp 2 (y i) : EuclideanSpace ℝ (Fin d))‖ = 1 :=
    fun i => (norm_one_iff _).mpr (hy i)
  have hYinj : Function.Injective (fun i => (WithLp.toLp 2 (y i) : EuclideanSpace ℝ (Fin d))) :=
    fun i j h => hinj (congrArg WithLp.ofLp h)
  obtain ⟨Y', h1, h2, h3⟩ := D4Packing.Radial.lem_contraction d hd n _ hYn hYinj z hz
  refine ⟨fun i => (Y' i).ofLp, fun i => (norm_one_iff _).mp (h1 i), fun i j hij => ?_, fun i => ?_⟩
  · have h := h2 i j hij
    unfold D4Packing.Radial.ell at h
    rw [inner_eq, inner_eq] at h
    exact h
  · have h := h3 i
    unfold D4Packing.Radial.ell at h
    rw [inner_eq] at h
    exact h

end D4Packing.Rigidity
