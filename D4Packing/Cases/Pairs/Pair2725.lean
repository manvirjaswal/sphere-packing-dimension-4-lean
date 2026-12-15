/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.Chord

/-!
# Proposition 6.1: the pair (27,25)

Proposition 6.1 (`prop_2725`) through Lemma 4.2 and its certificate, with the numbers of its proof:
`T`, `A_r`, and the larger constants, slopes and mark bounds of the certificate.
-/

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

/-- The constants `(b₀₀, b₀₁, b₁₁) = (0.5, 0.528812, 0.553)` of the certificate of Proposition
6.1. -/
noncomputable def b2725 (r s : Fin 2) : ℝ :=
    if r = 0 ∧ s = 0 then 0.5 else if r = 1 ∧ s = 1 then 0.553 else 0.528812

/-- The slopes `w = ((0.174718, 0.146679), (0.410867, 0.354625))` of the certificate, row `r`,
column `s`. -/
noncomputable def w2725 (r s : Fin 2) : ℝ :=
  if r = 0 then (if s = 0 then 0.174718 else 0.146679) else (if s = 0 then 0.410867 else 0.354625)

/-- The mark bounds `ū = (0.164909, 0.278366)` of the certificate. -/
noncomputable def h2725 (r : Fin 2) : ℝ := if r = 0 then 0.164909 else 0.278366

/-- The certificate of Proposition 6.1 excludes the system (𝒮) with class `0` the 25 inner points
(window `[2, 2.11525]`), class `1` the two outer points (window `[2.115246, 2.572730]`), the caps
(4.2) with the certificate's `b`, `w` in place of `κ(a_r, a_s)`, `w_rs`, and the mark set
`{0 ≤ u_i ≤ ū_{r_i}, Σ u_i = 1}` with the certificate's `ū`. -/
def Check2725 : Prop := ¬ Solvable (cls2 (n := 27) 25) (Ubox (cls2 25) h2725)
    (capGen vStd b2725 w2725)

theorem T2725 : Tstd 25 2 0 = 1 + 2 * P 0.115246 := by unfold Tstd; rw [K1_a1]; push_cast; ring

/-- The value `T = 2.2559653…` of the proof of Proposition 6.1, and no window is shortened:
`K₁(2.115246) − K₁(2.572730) < T` and `1 − K₁(2.11525) < T`. -/
theorem T2725_facts : 2.2559653 < Tstd 25 2 0 ∧ Tstd 25 2 0 < 2.2559654 ∧
    K1 2.115246 - K1 2.572730 < Tstd 25 2 0 ∧ 1 - K1 2.11525 < Tstd 25 2 0 := by
  rw [T2725, K1_a1, K1_v1, K1_v0]; unfold P; norm_num

/-- The values `A₀ = 0.164908…` and `A₁ = 0.278365…` of the proof of Proposition 6.1, at most the
certificate's `ū_r`. -/
theorem A2725 : chordA aStd vStd (Tstd 25 2 0) 0 ≤ 0.164909 ∧ 0.164908 < chordA aStd vStd
    (Tstd 25 2 0) 0 ∧
    chordA aStd vStd (Tstd 25 2 0) 1 ≤ 0.278366 ∧ 0.278365 < chordA aStd vStd (Tstd 25 2 0) 1 := by
  unfold chordA aStd vStd; simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
  rw [T2725]; simp only [K1_two, K1_v0, K1_a1, K1_v1]; unfold P; norm_num

/-- The slopes `w_rs` of Lemma 4.2 are at most those of the certificate. -/
theorem w2725_le (r s : Fin 2) (hr : r = 0 ∨ r = 1) (hs : s = 0 ∨ s = 1) :
    slopeW aStd vStd (chordD aStd vStd (Tstd 25 2 0)) r s ≤ w2725 r s := by
  rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;>
  · unfold slopeW chordD chordA aStd vStd w2725; simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [T2725]; simp only [K1_two, K1_v0, K1_a1, K1_v1]; unfold P; norm_num

/-- `κ(a_r, a_s) ≤ b_rs`: `κ(2, 2) = 0.5`, `κ(2, 2.115246) = 0.5288115…`,
`κ(2.115246, 2.115246) = 0.55299…`. -/
theorem b2725_ge (r s : Fin 2) (hr : r = 0 ∨ r = 1) (hs : s = 0 ∨ s = 1) :
    kapA aStd r s ≤ b2725 r s := by
  rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;>
  · unfold kapA kap aStd b2725; norm_num

/-- **Proposition 6.1.** Let 25 points of `ℝ⁴` have norms in `[2, 2.11525]` and two more have norms
in `[2.115246, 2.572730]`, all at mutual distances at least `2`. Then `Σ K₁ < 24`. (From Lemma 4.2
and `Check2725`; the first 25 points are the inner ones.) -/
theorem prop_2725 (H : LemChord) (C : Check2725) (y : Fin 27 → E4) (hsep : Sep 2 y)
    (hin : ∀ i : Fin 27, i.val < 25 → 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.11525)
    (hout : ∀ i : Fin 27, 25 ≤ i.val → 2.115246 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.572730) :
    ∑ i, K1 ‖y i‖ < 24 := by
  have hnorm : ∀ i : Fin 27, 2 ≤ ‖y i‖ := by
    intro i; by_cases h : i.val < 25
    · exact (hin i h).1
    · linarith [(hout i (by omega)).1]
  have hwin : ∀ i : Fin 27, aStd (cls2 25 i) ≤ ‖y i‖ ∧ ‖y i‖ ≤ vStd (cls2 25 i) := by
    intro i; unfold cls2 aStd vStd
    by_cases h : i.val < 25
    · simp only [h, ↓reduceIte]; exact hin i h
    · simp only [h, ↓reduceIte, Fin.isValue, one_ne_zero]; exact hout i (by omega)
  have hT := T2725_facts
  have hA := A2725
  have key := close_std_win H 25 (by norm_num) (by norm_num) 0 le_rfl (by norm_num)
      (by linarith [hT.1]) y
    hnorm hsep hwin (by norm_num)
  have : ∑ i, K1 ‖y i‖ < 24 - 0 := by
    apply key
    intro hS
    apply C
    unfold ChordSolvable at hS
    rw [chordT_std (by norm_num)] at hS
    refine solvable_mono (b := kapA aStd)
        (w := slopeW aStd vStd (chordD aStd vStd (Tstd 25 (27 - 25) 0)))
      (h := hStd 25 (27 - 25) 0) ?_ ?_ ?_ hS
    · intro i j _; exact b2725_ge _ _ (cls2_cases 25 i) (cls2_cases 25 j)
    · intro i j _; exact w2725_le _ _ (cls2_cases 25 i) (cls2_cases 25 j)
    · intro i
      unfold hStd h2725
      rcases cls2_cases 25 i with h | h <;> rw [h] <;>
          simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
      · exact (min_le_right _ _).trans hA.1
      · exact (min_le_right _ _).trans hA.2.2.1
  simpa using this

end D4Packing.CasePairs
