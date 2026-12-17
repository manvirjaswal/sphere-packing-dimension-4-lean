/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Bridge.Defs

/-!
# Data: the Chebyshev recurrence up to degree 17

The recurrence `U_{k+2} = 2t U_{k+1} − U_k` of the Chebyshev polynomials of the second kind at
`k ≤ 17`, and a sum over `1 ≤ k ≤ 17` written out, used to expand `Z_k` in `CaseTop`.
-/

namespace D4Packing.Bridge

theorem Uk_e0 (t : ℝ) : D4Packing.TwoClass.Uk 0 t = 1 := rfl
theorem Uk_e1 (t : ℝ) : D4Packing.TwoClass.Uk 1 t = 2 * t := rfl
theorem Uk_e2 (t : ℝ) : D4Packing.TwoClass.Uk 2 t = 2 * t * D4Packing.TwoClass.Uk 1 t - D4Packing.TwoClass.Uk 0 t := rfl
theorem Uk_e3 (t : ℝ) : D4Packing.TwoClass.Uk 3 t = 2 * t * D4Packing.TwoClass.Uk 2 t - D4Packing.TwoClass.Uk 1 t := rfl
theorem Uk_e4 (t : ℝ) : D4Packing.TwoClass.Uk 4 t = 2 * t * D4Packing.TwoClass.Uk 3 t - D4Packing.TwoClass.Uk 2 t := rfl
theorem Uk_e5 (t : ℝ) : D4Packing.TwoClass.Uk 5 t = 2 * t * D4Packing.TwoClass.Uk 4 t - D4Packing.TwoClass.Uk 3 t := rfl
theorem Uk_e6 (t : ℝ) : D4Packing.TwoClass.Uk 6 t = 2 * t * D4Packing.TwoClass.Uk 5 t - D4Packing.TwoClass.Uk 4 t := rfl
theorem Uk_e7 (t : ℝ) : D4Packing.TwoClass.Uk 7 t = 2 * t * D4Packing.TwoClass.Uk 6 t - D4Packing.TwoClass.Uk 5 t := rfl
theorem Uk_e8 (t : ℝ) : D4Packing.TwoClass.Uk 8 t = 2 * t * D4Packing.TwoClass.Uk 7 t - D4Packing.TwoClass.Uk 6 t := rfl
theorem Uk_e9 (t : ℝ) : D4Packing.TwoClass.Uk 9 t = 2 * t * D4Packing.TwoClass.Uk 8 t - D4Packing.TwoClass.Uk 7 t := rfl
theorem Uk_e10 (t : ℝ) : D4Packing.TwoClass.Uk 10 t = 2 * t * D4Packing.TwoClass.Uk 9 t - D4Packing.TwoClass.Uk 8 t := rfl
theorem Uk_e11 (t : ℝ) : D4Packing.TwoClass.Uk 11 t = 2 * t * D4Packing.TwoClass.Uk 10 t - D4Packing.TwoClass.Uk 9 t := rfl
theorem Uk_e12 (t : ℝ) : D4Packing.TwoClass.Uk 12 t = 2 * t * D4Packing.TwoClass.Uk 11 t - D4Packing.TwoClass.Uk 10 t := rfl
theorem Uk_e13 (t : ℝ) : D4Packing.TwoClass.Uk 13 t = 2 * t * D4Packing.TwoClass.Uk 12 t - D4Packing.TwoClass.Uk 11 t := rfl
theorem Uk_e14 (t : ℝ) : D4Packing.TwoClass.Uk 14 t = 2 * t * D4Packing.TwoClass.Uk 13 t - D4Packing.TwoClass.Uk 12 t := rfl
theorem Uk_e15 (t : ℝ) : D4Packing.TwoClass.Uk 15 t = 2 * t * D4Packing.TwoClass.Uk 14 t - D4Packing.TwoClass.Uk 13 t := rfl
theorem Uk_e16 (t : ℝ) : D4Packing.TwoClass.Uk 16 t = 2 * t * D4Packing.TwoClass.Uk 15 t - D4Packing.TwoClass.Uk 14 t := rfl
theorem Uk_e17 (t : ℝ) : D4Packing.TwoClass.Uk 17 t = 2 * t * D4Packing.TwoClass.Uk 16 t - D4Packing.TwoClass.Uk 15 t := rfl

theorem sum_Icc17 (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 17, f k = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11
      + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 := by
  have hI : Finset.Icc 1 17
      = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17} : Finset ℕ) := by decide
  rw [hI]
  simp [Finset.sum_insert]
  ring

end D4Packing.Bridge
