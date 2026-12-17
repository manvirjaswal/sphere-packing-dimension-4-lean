/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Marked.TwoClass.SmallForms
import D4Packing.Positivity.Zonal.Main

/-!
# Lemma 4.1 (a) for scalar coefficients, in the form the certificates use

`zonalPSD` proves the statement `D4Packing.TwoClass.ZonalPSD` of `Marked/TwoClass/SmallForms.lean`
from `zonal`.
-/

namespace D4Packing.KernelPSD

/-- The Chebyshev polynomials `D4Packing.TwoClass.Uk` used by the certificates are the `Uk` of this
folder. -/
theorem Uk_eq (t : ℝ) : ∀ k : ℕ, D4Packing.TwoClass.Uk k t = Uk k t ∧ D4Packing.TwoClass.Uk
    (k + 1) t = Uk (k + 1) t := by
  intro k
  induction k with
  | zero => exact ⟨by simp [D4Packing.TwoClass.Uk, Uk], by simp [D4Packing.TwoClass.Uk, Uk]⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    simp only [D4Packing.TwoClass.Uk, Uk, ih.1, ih.2]

/-- The statement `ZonalPSD` (Lemma 4.1 (a) for `1 × 1` matrices) holds. -/
theorem zonalPSD : D4Packing.TwoClass.ZonalPSD := by
  intro k _ n x cf hx
  have h := zonal k n x cf hx
  simp only [← (Uk_eq _ k).1] at h
  exact h

end D4Packing.KernelPSD
