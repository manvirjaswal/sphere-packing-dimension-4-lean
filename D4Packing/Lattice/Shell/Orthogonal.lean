/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Lattice.Shell.Table

/-!
# `2u₁, …, 2u₂₄` is an orthogonal image of `R₀`

The orthogonal involution `B(x) = ((x₁ + x₂)/√2, (x₁ − x₂)/√2, (x₃ + x₄)/√2, (x₃ − x₄)/√2)` maps the
set `R₀` of the vectors of norm `2` of `√2D₄` onto the doubled roots `2u₁, …, 2u₂₄` of Section 5.1,
as Section 7 uses.
-/

namespace D4Packing.PackingBounds

open Real D4Packing.Rigidity

/-- The map `B(x) = ((x₁ + x₂)/√2, (x₁ − x₂)/√2, (x₃ + x₄)/√2, (x₃ − x₄)/√2)`. -/
noncomputable def D4blocks (x : E4) : E4 :=
  WithLp.toLp 2 ![(x 0 + x 1) / √2, (x 0 - x 1) / √2,
    (x 2 + x 3) / √2, (x 2 - x 3) / √2]

theorem D4blocks_involutive : Function.Involutive D4blocks := by
  intro x
  have plus (a b : ℝ) : ((a + b) / √2 + (a - b) / √2) / √2 = a := by
    field_simp
    nlinarith [congrArg (fun t : ℝ => a * t) (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))]
  have minus (a b : ℝ) : ((a + b) / √2 - (a - b) / √2) / √2 = b := by
    field_simp
    nlinarith [congrArg (fun t : ℝ => b * t) (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))]
  ext j
  fin_cases j
  · exact plus (x 0) (x 1)
  · exact minus (x 0) (x 1)
  · exact plus (x 2) (x 3)
  · exact minus (x 2) (x 3)

/-- The map `B` as a linear isometry of `ℝ⁴`, its own inverse. -/
noncomputable def D4B : E4 ≃ₗᵢ[ℝ] E4 where
  toFun := D4blocks
  invFun := D4blocks
  left_inv := D4blocks_involutive
  right_inv := D4blocks_involutive
  map_add' x y := by
    ext j
    fin_cases j <;> simp [D4blocks] <;> ring
  map_smul' c x := by
    ext j
    fin_cases j <;> simp [D4blocks] <;> ring
  norm_map' x := by
    change ‖D4blocks x‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    apply congrArg Real.sqrt
    simp [Fin.sum_univ_four, D4blocks, Real.norm_eq_abs, sq_abs, div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring

theorem D4B_apply (x : E4) : D4B x =
    WithLp.toLp 2 ![(x 0 + x 1) / √2, (x 0 - x 1) / √2,
      (x 2 + x 3) / √2, (x 2 - x 3) / √2] := rfl

/-- The doubled root `2uᵢ` as a point of `ℝ⁴`. -/
noncomputable def D4doubled (i : Fin 24) : E4 :=
  WithLp.toLp 2 (fun k => (U2 i k : ℝ))

theorem D4B_short (i : Fin 24) : D4B (D4short i) = D4doubled i := by
  have check : ∀ i : Fin 24,
      D4rowZ i 0 + D4rowZ i 1 = U2 i 0 ∧ D4rowZ i 0 - D4rowZ i 1 = U2 i 1 ∧
      D4rowZ i 2 + D4rowZ i 3 = U2 i 2 ∧ D4rowZ i 2 - D4rowZ i 3 = U2 i 3 := by
    decide +kernel
  obtain ⟨h0, h1, h2, h3⟩ := check i
  have h : √2 ≠ 0 := by positivity
  rw [D4B_apply]
  ext j
  fin_cases j <;>
    simp [D4short, D4scale, D4doubled, ← mul_add, ← mul_sub, h, mul_div_cancel_left₀]
  · exact_mod_cast h0
  · exact_mod_cast h1
  · exact_mod_cast h2
  · exact_mod_cast h3

theorem D4B_shell : D4B '' D4Shell = Set.range D4doubled := by
  rw [D4_shell_range]
  ext x
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, (D4B_short i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨D4short i, Set.mem_range_self i, D4B_short i⟩

end D4Packing.PackingBounds
