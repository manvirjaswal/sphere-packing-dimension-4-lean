/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.Basic
import D4Packing.Cases.Steps
import D4Packing.Cases.Finite
import D4Packing.Cases.Removal
import D4Packing.Cases.Pole

/-!
# Lemma 4.2 and Lemma 5.8 as hypotheses, and the system of Lemma 6.3

The statements that the closings of Section 6 take as hypotheses: Lemma 4.2 (`LemChord`, proved in
`EngineBridge.lean`) and Lemma 5.8 restricted (`LemStabpoleRestricted`); the system of Lemma 6.3
(`StepSolvable`) and the bound of a rung of a ladder (`RungBound`). Lemmas 6.3, 6.4, 6.5, 6.11 and
E.2 are theorems of `Cases`.
-/

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

variable {κ : Type*}

/-- Lemma 4.2 in the form used in Section 6: points of norm at least `2` at mutual distances at
least `2`, sorted into classes with windows `[a_r, v_r] ⊂ [2, 2.64]` and `K₁(a_r) > K₁(v_r)` or
`a_r = v_r`; `σ ≥ 0`, `T > 0` and `ū_r ∈ [min{1, A_r}, 1]`. If `Σ K₁(s_i) ≥ 24 − σ` and
`Σ_i ū_{r_i} ≥ 1`, there are marks `0 ≤ u_i ≤ ū_{r_i}` with `Σ u_i = 1`, `s_i ≤ a_r + d_r u_i`, and
every cosine below the caps (4.2). -/
def LemChord : Prop :=
  ∀ (κ : Type) (n : ℕ) (y : Fin n → E4) (cls : Fin n → κ) (a v h : κ → ℝ) (σ : ℝ),
    (∀ i, 2 ≤ ‖y i‖) → Sep 2 y →
    (∀ i, a (cls i) ≤ ‖y i‖ ∧ ‖y i‖ ≤ v (cls i)) →
    (∀ i, 2 ≤ a (cls i) ∧ v (cls i) ≤ 2.64) →
    (∀ i, K1 (v (cls i)) < K1 (a (cls i)) ∨ a (cls i) = v (cls i)) →
    0 ≤ σ → 0 < chordT cls a σ →
    (∀ i, min 1 (chordA a v (chordT cls a σ) (cls i)) ≤ h (cls i) ∧ h (cls i) ≤ 1) →
    24 - σ ≤ ∑ i, K1 ‖y i‖ → 1 ≤ ∑ i, h (cls i) →
    ∃ u : Fin n → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ h (cls i)) ∧ ∑ i, u i = 1 ∧
      (∀ i, ‖y i‖ ≤ a (cls i) + chordD a v (chordT cls a σ) (cls i) * u i) ∧
      ∀ i j, i ≠ j → inner ℝ (dir (y i)) (dir (y j)) ≤
        capGen v (kapA a) (slopeW a v (chordD a v (chordT cls a σ))) (cls i) (cls j) (u i) (u j)

/-- The mark bounds `ū_r = min{1, (v_r − a_r)/d_r}` of Lemma 6.3. -/
noncomputable def stepH (a v d : κ → ℝ) (r : κ) : ℝ := min 1 ((v r - a r) / d r)
/-- The shortened upper ends `v'_r = min{v_r, a_r + d_r}` of Lemma 6.3. -/
noncomputable def stepV (a v d : κ → ℝ) (r : κ) : ℝ := min (v r) (a r + d r)

/-- The system of Lemma 6.3 has a solution: the caps (4.2) with the steps `d_r` and `v'_r` in place
of `v_r`, and the mark bounds `ū_r = min{1, (v_r − a_r)/d_r}`. -/
def StepSolvable {n : ℕ} (cls : Fin n → κ) (a v d : κ → ℝ) : Prop :=
  Solvable cls (Ubox cls (stepH a v d)) (capGen (stepV a v d) (kapA a) (slopeW a (stepV a v d) d))

/-- `L = Σ_i (s_i − a_{r_i})/d_{r_i}` of Lemma 6.3. -/
noncomputable def stepL {n : ℕ} (y : Fin n → E4) (cls : Fin n → κ) (a d : κ → ℝ) : ℝ :=
  ∑ i, (‖y i‖ - a (cls i)) / d (cls i)

/-- Every set of `N` inner and `m` outer points (as in `InOut`) with all outer norms at most `R` has
`Σ K₁ < 24 − η`. -/
def RungBound (N m : ℕ) (η R : ℝ) : Prop :=
  ∀ Y : Finset E4, D4Packing.Cases.InOut N m Y → (∀ y ∈ Y, ρ < ‖y‖ → ‖y‖ ≤ R) → ∑ y ∈ Y,
      K1 ‖y‖ < 24 - η

/-- `S_* = 9/500` of Lemma 5.8. -/
noncomputable def Sstar : ℝ := 9 / 500

/-- Lemma 5.8 for the first 24 norms at most `2.11525`: if 24 points of `ℝ⁴` have norms
`s_1, …, s_24` in `[2, 2.11525]` and one more point has norm in `[2, 2.64]`, all at mutual distances
at least `2`, then `Σ_{i ≤ 24} (s_i − 2) > S_*`. -/
def LemStabpoleRestricted : Prop :=
  ∀ (y : Fin 24 → E4) (ys : E4), Sep 2 y → (∀ i, 2 ≤ dist (y i) ys) →
    (∀ i, 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.11525) → 2 ≤ ‖ys‖ → ‖ys‖ ≤ 2.64 →
    Sstar < ∑ i, (‖y i‖ - 2)

end D4Packing.CasePairs
