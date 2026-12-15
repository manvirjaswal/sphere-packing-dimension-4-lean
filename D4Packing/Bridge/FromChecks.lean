/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib
import D4Packing.Bridge.Capture
import D4Packing.Bridge.CoverInd

/-!
# Lemma D.6 and Proposition 5.5 from the checks of the certificates

The two covering statements of Lemma D.6 in the form `LemC26` (the 28 patterns of the deposit at
`13/50`, and 4 patterns `classM18` of the deposit at `18/100`, which are not shown here to be four
of the 28), from the two checks of its search (Section D.6), and Proposition 5.5 from Proposition
5.3 and eight finite checks: these two and the six of `thm_bridge_of_lemC26`. The statement of Lemma
D.6 that one of the 28 patterns is the Gram matrix of 12 roots is not used in this package and is
left out. A check is the statement that the deposit's certificate exists and passes the tests of the
deposit's checker; it is a hypothesis here, not evaluated in Lean.
-/

namespace D4Packing.Bridge
noncomputable section

/-- The search of Lemma D.6 at `13/50`: the certificate of the search for the 28 patterns (`class2`,
the entries doubled) at the bound `13/50` and the cap `891/1024 = 3564/4096` exists, with its level
lists, eigenvalue enclosures, Lagrangian discards and signed permutations as `CoverCheck` states
them (the test of the deposit's `c26_levels.py`). -/
def C26CoverCheck : Prop := CoverCheck class2 (13 / 50)

/-- The search of Lemma D.6 at `18/100`: the same for the 4 patterns `class18` at the bound `18/100`
and the cap `891/1024`. -/
def C18CoverCheck : Prop := CoverCheck class18 (18 / 100)

theorem roundCover_c26 (h : C26CoverCheck) : RoundCover classM (13 / 50) := by
  have h1 := cover_sound class2 (13 / 50) h
  have e : (((13 / 50 : ℚ)) : ℝ) = 13 / 50 := by norm_num
  rw [e] at h1
  exact h1

theorem roundCover_c18 (h : C18CoverCheck) : RoundCover classM18 (18 / 100) := by
  have h1 := cover_sound class18 (18 / 100) h
  have e : (((18 / 100 : ℚ)) : ℝ) = 18 / 100 := by norm_num
  rw [e] at h1
  exact h1

/-- Lemma D.6 in the form `LemC26` (the 28 patterns at `13/50`, the 4 patterns `classM18` at
`18/100`), from the two checks of its search. -/
theorem lemC26_of_checks (h26 : C26CoverCheck) (h18 : C18CoverCheck) : LemC26 :=
  ⟨roundCover_c26 h26, roundCover_c18 h18⟩

/-- **Proposition 5.5.** Every `(4,24,318/625)` code with `𝓕 < 1` has labeling distance at most
`3/5`. (With Proposition 5.3 and eight finite checks of the certificates of Section D.6 as
hypotheses: the two of the search of Lemma D.6, `C26CoverCheck` and `C18CoverCheck`, and the six of
`thm_bridge_of_lemC26`.) -/
theorem thm_bridge (hcap : PropCapture) (h26 : C26CoverCheck) (h18 : C18CoverCheck)
    (h9 : TriM9Check) (h10 : TriM10Check) (h11 : TriM11Check) (hB : BoxesCheck) (hL : LineRowsCheck)
    (hX : ExclChecks) (W : Fin 24 → E4) (hW : IsCode (318 / 625) W) (hF : Fen W < 1) :
    labDist W ≤ 3 / 5 :=
  thm_bridge_of_lemC26 hcap (lemC26_of_checks h26 h18) h9 h10 h11 hB hL hX W hW hF

/-- Proposition 5.5 in the definitions of `D4Packing.Capture` (`D4Packing.Capture.ThmBridgeAt 1`,
written out), from the same hypotheses as `thm_bridge`. -/
theorem thm_bridge_at_one_C_checks (hcap : PropCapture) (h26 : C26CoverCheck) (h18 : C18CoverCheck)
    (h9 : TriM9Check) (h10 : TriM10Check) (h11 : TriM11Check) (hB : BoxesCheck) (hL : LineRowsCheck)
    (hX : ExclChecks) : ∀ W : Fin 24 → D4Packing.Capture.E4,
    D4Packing.Capture.IsCode (318 / 625) W → D4Packing.Capture.Fen W < 1 →
    D4Packing.Capture.labDist W ≤ 3 / 5 :=
  thm_bridge_at_one_C hcap (lemC26_of_checks h26 h18) h9 h10 h11 hB hL hX

end

end D4Packing.Bridge
