/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Engine.Positivity

/-!
# Lemma 4.4: three-point forms

The proofs of Lemma 4.4 (a) and (b) from Lemma 4.1 (b). The vectors and index sets
of the forms are in `D4Packing.StatementDefs`.
-/

namespace D4Packing.Engine
open Finset Matrix D4Packing.PackingBounds
open scoped Classical

variable {ι C : Type*} [Fintype ι] [Fintype C]


/-! ## Part (a) -/

theorem eA_zero {D : C → ℤ} {k : ℕ} (a : Fin (if k = 0 then 1 else 0) → ℝ) (hk : k ≠ 0) :
    (eA (D := D) a) = 0 := by
  funext z
  rcases z with t | t
  · exact absurd t.2 (by simp [hk])
  · rfl


/-- **Lemma 4.4 (a).** Let `r` be a class, `k ≥ 0`, and `0 ≤ u_i ≤ ū_{r_i}`. Let `α ∈ {0, 1}`, with
`α = 1` only if `ū_r > 0`, and let the `Ψ_i` be formed as in Section 4.3 with integers `D_α[r, s]`
and a matrix `F = F_{α,r,k}`. Then `Σ_{r_i = r} ω_α(i) Ψ_i ≥ 0`. (Here `F` is positive semidefinite,
`ū` is `h`, and `Ψ_i` is `formB x i F (qA D k cls x i) k (eA a)`.) -/
theorem lem_root_a (cls : ι → C) (h : C → ℝ) (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ h (cls i))
    (x : ι → E4) (hx : ∀ i, ‖x i‖ = 1) (r : C) (k : ℕ) (α : Fin 2) (hα : α = 1 → 0 < h r)
        (D : C → ℤ)
    (F : Matrix (IdxA C D k) (IdxA C D k) ℝ) (hF : F.PosSemidef)
        (a : Fin (if k = 0 then 1 else 0) → ℝ) :
    0 ≤ ∑ i ∈ univ.filter (fun i => cls i = r),
      omega h r u α i * formB x i F (qA D k cls x i) k (eA a) := by
  have _ := hα
  refine Finset.sum_nonneg fun i hi => mul_nonneg ?_ ?_
  · have hr : cls i = r := (Finset.mem_filter.mp hi).2
    have hui := hu i
    rw [hr] at hui
    unfold omega
    split_ifs with h1 h2
    · exact zero_le_one
    · have hpos : 0 < h r := lt_of_le_of_ne (hui.1.trans hui.2) (Ne.symm h2)
      rw [sub_nonneg, div_le_one hpos]
      exact hui.2
    · exact hui.1
  · exact lem_positivity_b x hx i F hF _ k _ (fun hk => eA_zero a hk)

/-! ## Part (b) -/

theorem eB_zero {h : C → ℝ} {D : C → ℤ} {k : ℕ} (a : Fin (if k = 0 then 1 else 0) → ℝ)
    (hk : k ≠ 0) :
    (eB (h := h) (D := D) a) = 0 := by
  funext z
  rcases z with t | t
  · exact absurd t.2 (by simp [hk])
  · rfl

/-- **Lemma 4.4 (b).** Let `r` be a class, `k ≥ 0`, and `0 ≤ u_i ≤ ū_{r_i}`. Let the `Ψ^M_i` be
formed as in Section 4.3 with integers `D′[r, s]` and a matrix `F = F′` with the further blocks.
Then `Σ_{r_i = r} Σ_M u_M Ψ^M_i ≥ 0`. (Here `F′` is positive semidefinite, `M` runs over the points
of classes with `ū_s > 0`, and `Ψ^M_i` is `formB x i F (qB h D k cls x i M) k (eB a)`.) -/
theorem lem_root_b (cls : ι → C) (h : C → ℝ) (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ h (cls i))
    (x : ι → E4) (hx : ∀ i, ‖x i‖ = 1) (r : C) (k : ℕ) (D : C → ℤ)
    (F : Matrix (IdxB C h D k) (IdxB C h D k) ℝ) (hF : F.PosSemidef)
        (a : Fin (if k = 0 then 1 else 0) → ℝ) :
    0 ≤ ∑ i ∈ univ.filter (fun i => cls i = r), ∑ M ∈ univ.filter (fun M => 0 < h (cls M)),
      u M * formB x i F (qB h D k cls x i M) k (eB a) := by
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun M _ => mul_nonneg (hu M).1 ?_
  exact lem_positivity_b x hx i F hF _ k _ (fun hk => eB_zero a hk)

end D4Packing.Engine
