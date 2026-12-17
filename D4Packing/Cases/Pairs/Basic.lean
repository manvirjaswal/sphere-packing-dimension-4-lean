/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Counts.Table
import D4Packing.Cases.Common

/-!
# The system used by the bounds of Section 6

The solvability conditions used with Lemma 4.2, and bounds on `ρ`, `ζ` and `K₁`.
The caps, chord parameters and constants used in these conditions are in
`D4Packing.StatementDefs`.
-/

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

theorem norm_dir {y : E4} (hy : y ≠ 0) : ‖dir y‖ = 1 := by
  unfold dir; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

variable {κ : Type*}

/-- The system (𝒮) with classes `cls`, mark set `U` and caps `β` has a solution: unit vectors
`x_1, …, x_n` of `ℝ⁴` and `u ∈ U` with `x_ij ≤ β_{r_i r_j}(u_i, u_j)` for `i ≠ j`. -/
def Solvable {n : ℕ} (cls : Fin n → κ) (U : Set (Fin n → ℝ)) (β : κ → κ → ℝ → ℝ → ℝ) : Prop :=
  ∃ x : Fin n → E4, (∀ i, ‖x i‖ = 1) ∧ ∃ u ∈ U, ∀ i j,
      i ≠ j → inner ℝ (x i) (x j) ≤ β (cls i) (cls j) (u i) (u j)

/-- Larger constants, slopes and mark bounds only enlarge the system, as in the proof of Proposition
6.1 ("which only enlarges the domains"). -/
theorem solvable_mono {n : ℕ} {cls : Fin n → κ} {v : κ → ℝ} {b b' w w' : κ → κ → ℝ} {h h' : κ → ℝ}
    (hb : ∀ i j : Fin n, i ≠ j → b (cls i) (cls j) ≤ b' (cls i) (cls j))
    (hw : ∀ i j : Fin n, i ≠ j → w (cls i) (cls j) ≤ w' (cls i) (cls j))
    (hh : ∀ i : Fin n, h (cls i) ≤ h' (cls i))
    (hS : Solvable cls (Ubox cls h) (capGen v b w)) : Solvable cls (Ubox cls h')
        (capGen v b' w') := by
  obtain ⟨x, hx, u, ⟨hu, hsum⟩, hcap⟩ := hS
  refine ⟨x, hx, u, ⟨fun i => ⟨(hu i).1, (hu i).2.trans (hh i)⟩, hsum⟩, fun i j hij => ?_⟩
  refine (hcap i j hij).trans ?_
  unfold capGen
  apply min_le_min le_rfl (min_le_min ?_ le_rfl)
  have h1 := hb i j hij
  have h2 : w (cls i) (cls j) * u i ≤ w' (cls i) (cls j) * u i :=
    mul_le_mul_of_nonneg_right (hw i j hij) (hu i).1
  have h3 : w (cls j) (cls i) * u j ≤ w' (cls j) (cls i) * u j :=
    mul_le_mul_of_nonneg_right (hw j i (Ne.symm hij)) (hu j).1
  linarith

/-! ### The parameters of Lemma 4.2 -/

/-- The system (𝒮) of Lemma 4.2 for classes `cls`, windows `[a_r, v_r]`, `σ` and mark bounds `ū_r`
has a solution: the caps (4.2) and the mark set `{0 ≤ u_i ≤ ū_{r_i}, Σ u_i = 1}`. -/
def ChordSolvable {n : ℕ} (cls : Fin n → κ) (a v h : κ → ℝ) (σ : ℝ) : Prop :=
  Solvable cls (Ubox cls h) (capGen v (kapA a) (slopeW a v (chordD a v (chordT cls a σ))))

/-! ### Numerical facts -/

theorem ρ_gt : (2.115246 : ℝ) < ρ := by rw [ρ_eq]; linarith [r_w_gt]
theorem ρ_lt : ρ < (2.11525 : ℝ) := by rw [ρ_eq]; linarith [r_w_lt]
theorem ζ_lt : ζ < (2.572730 : ℝ) := by linarith [ζ_bounds.2]

theorem K1_P {s : ℝ} (h2 : 2 ≤ s) (hs : s ≤ 2.572729) : K1 s = P (s - 2) :=
  K1_eq_P_of_lt h2 (by linarith [ζ_bounds.1])

theorem K1_anti {s t : ℝ} (hs : 2 ≤ s) (hst : s ≤ t) : K1 t ≤ K1 s :=
  K1_antitoneOn (Set.mem_Ici.mpr hs) (Set.mem_Ici.mpr (hs.trans hst)) hst

theorem K1_le_one {s : ℝ} (hs : 2 ≤ s) : K1 s ≤ 1 := (K1_le_G hs).trans (G_le_one hs)

theorem G_eq {s : ℝ} (hs : s ≤ 2.64) : G s = ((2.64 - s) / 0.64) ^ 2 := by
  unfold G; rw [max_eq_left (by linarith)]

end D4Packing.CasePairs
