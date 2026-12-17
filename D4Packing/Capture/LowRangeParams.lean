/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Capture.LowRangeConfig

/-!
# Coverage of the class A cells

The 48 parameter rows in `D4Packing.StatementData.Capture` cover the region
`9/25 ≤ t ≤ 49/100`, `t/24 ≤ α₀ ≤ t`.
-/

namespace D4Packing.Capture.Files

/-- The hypotheses of a cell on `(t, α_0)`. -/
def CellHyp (P : RowP) (t a : ℝ) : Prop := P.t_lo ≤ t ∧ t ≤ P.rho ^ 2 ∧ P.a_lo ≤ a ∧ a ≤ P.a_hi

set_option maxHeartbeats 4000000 in
/-- The 48 cells cover the region: every `t ∈ [9/25, 49/100]` and `α_0 ∈ [t/24, t]` lie in some
cell. -/
theorem cover (t a : ℝ) (h1 : 9 / 25 ≤ t) (h2 : t ≤ 49 / 100) (h3 : t ≤ 24 * a) (h4 : a ≤ t) :
    ∃ k : Fin 48, CellHyp (cellP k) t a := by
  rcases le_or_gt t (961 / 2500 : ℝ) with ht0 | ht0
  · rcases le_or_gt a (1 / 25 : ℝ) with ha | ha
    · exact ⟨1, by show CellHyp cell1 t a; unfold CellHyp cell1; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (1 / 20 : ℝ) with ha | ha
    · exact ⟨2, by show CellHyp cell2 t a; unfold CellHyp cell2; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (3 / 50 : ℝ) with ha | ha
    · exact ⟨3, by show CellHyp cell3 t a; unfold CellHyp cell3; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (13 / 200 : ℝ) with ha | ha
    · exact ⟨4, by show CellHyp cell4 t a; unfold CellHyp cell4; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (7 / 100 : ℝ) with ha | ha
    · exact ⟨5, by show CellHyp cell5 t a; unfold CellHyp cell5; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (3 / 40 : ℝ) with ha | ha
    · exact ⟨0, by show CellHyp cell0 t a; unfold CellHyp cell0; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (2 / 25 : ℝ) with ha | ha
    · exact ⟨6, by show CellHyp cell6 t a; unfold CellHyp cell6; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (9 / 100 : ℝ) with ha | ha
    · exact ⟨7, by show CellHyp cell7 t a; unfold CellHyp cell7; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (1 / 10 : ℝ) with ha | ha
    · exact ⟨8, by show CellHyp cell8 t a; unfold CellHyp cell8; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (3 / 25 : ℝ) with ha | ha
    · exact ⟨9, by show CellHyp cell9 t a; unfold CellHyp cell9; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (4 / 25 : ℝ) with ha | ha
    · exact ⟨10, by show CellHyp cell10 t a; unfold CellHyp cell10; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (1 / 5 : ℝ) with ha | ha
    · exact ⟨11, by show CellHyp cell11 t a; unfold CellHyp cell11; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (3 / 10 : ℝ) with ha | ha
    · exact ⟨12, by show CellHyp cell12 t a; unfold CellHyp cell12; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    exact ⟨13, by show CellHyp cell13 t a; unfold CellHyp cell13; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
  rcases le_or_gt t (256 / 625 : ℝ) with ht1 | ht1
  · rcases le_or_gt a (1 / 25 : ℝ) with ha | ha
    · exact ⟨1, by show CellHyp cell1 t a; unfold CellHyp cell1; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (1 / 20 : ℝ) with ha | ha
    · exact ⟨2, by show CellHyp cell2 t a; unfold CellHyp cell2; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (3 / 50 : ℝ) with ha | ha
    · exact ⟨3, by show CellHyp cell3 t a; unfold CellHyp cell3; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (13 / 200 : ℝ) with ha | ha
    · exact ⟨4, by show CellHyp cell4 t a; unfold CellHyp cell4; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (7 / 100 : ℝ) with ha | ha
    · exact ⟨5, by show CellHyp cell5 t a; unfold CellHyp cell5; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (3 / 40 : ℝ) with ha | ha
    · exact ⟨14, by show CellHyp cell14 t a; unfold CellHyp cell14; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (2 / 25 : ℝ) with ha | ha
    · exact ⟨6, by show CellHyp cell6 t a; unfold CellHyp cell6; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (9 / 100 : ℝ) with ha | ha
    · exact ⟨7, by show CellHyp cell7 t a; unfold CellHyp cell7; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (1 / 10 : ℝ) with ha | ha
    · exact ⟨8, by show CellHyp cell8 t a; unfold CellHyp cell8; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (3 / 25 : ℝ) with ha | ha
    · exact ⟨9, by show CellHyp cell9 t a; unfold CellHyp cell9; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (4 / 25 : ℝ) with ha | ha
    · exact ⟨10, by show CellHyp cell10 t a; unfold CellHyp cell10; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (1 / 5 : ℝ) with ha | ha
    · exact ⟨11, by show CellHyp cell11 t a; unfold CellHyp cell11; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (3 / 10 : ℝ) with ha | ha
    · exact ⟨12, by show CellHyp cell12 t a; unfold CellHyp cell12; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    exact ⟨13, by show CellHyp cell13 t a; unfold CellHyp cell13; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
  rcases le_or_gt t (1089 / 2500 : ℝ) with ht2 | ht2
  · rcases le_or_gt a (1 / 25 : ℝ) with ha | ha
    · exact ⟨17, by show CellHyp cell17 t a; unfold CellHyp cell17; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (1 / 20 : ℝ) with ha | ha
    · exact ⟨18, by show CellHyp cell18 t a; unfold CellHyp cell18; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (3 / 50 : ℝ) with ha | ha
    · exact ⟨15, by show CellHyp cell15 t a; unfold CellHyp cell15; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (13 / 200 : ℝ) with ha | ha
    · exact ⟨19, by show CellHyp cell19 t a; unfold CellHyp cell19; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (7 / 100 : ℝ) with ha | ha
    · exact ⟨20, by show CellHyp cell20 t a; unfold CellHyp cell20; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (3 / 40 : ℝ) with ha | ha
    · exact ⟨21, by show CellHyp cell21 t a; unfold CellHyp cell21; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (2 / 25 : ℝ) with ha | ha
    · exact ⟨16, by show CellHyp cell16 t a; unfold CellHyp cell16; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (9 / 100 : ℝ) with ha | ha
    · exact ⟨22, by show CellHyp cell22 t a; unfold CellHyp cell22; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (1 / 10 : ℝ) with ha | ha
    · exact ⟨23, by show CellHyp cell23 t a; unfold CellHyp cell23; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (3 / 25 : ℝ) with ha | ha
    · exact ⟨24, by show CellHyp cell24 t a; unfold CellHyp cell24; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (4 / 25 : ℝ) with ha | ha
    · exact ⟨25, by show CellHyp cell25 t a; unfold CellHyp cell25; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (1 / 5 : ℝ) with ha | ha
    · exact ⟨26, by show CellHyp cell26 t a; unfold CellHyp cell26; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (3 / 10 : ℝ) with ha | ha
    · exact ⟨27, by show CellHyp cell27 t a; unfold CellHyp cell27; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    exact ⟨28, by show CellHyp cell28 t a; unfold CellHyp cell28; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
  rcases le_or_gt t (4489 / 10000 : ℝ) with ht3 | ht3
  · rcases le_or_gt a (1 / 25 : ℝ) with ha | ha
    · exact ⟨17, by show CellHyp cell17 t a; unfold CellHyp cell17; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (1 / 20 : ℝ) with ha | ha
    · exact ⟨18, by show CellHyp cell18 t a; unfold CellHyp cell18; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (3 / 50 : ℝ) with ha | ha
    · exact ⟨31, by show CellHyp cell31 t a; unfold CellHyp cell31; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (13 / 200 : ℝ) with ha | ha
    · exact ⟨19, by show CellHyp cell19 t a; unfold CellHyp cell19; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (7 / 100 : ℝ) with ha | ha
    · exact ⟨20, by show CellHyp cell20 t a; unfold CellHyp cell20; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (3 / 40 : ℝ) with ha | ha
    · exact ⟨21, by show CellHyp cell21 t a; unfold CellHyp cell21; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (31 / 400 : ℝ) with ha | ha
    · exact ⟨29, by show CellHyp cell29 t a; unfold CellHyp cell29; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (2 / 25 : ℝ) with ha | ha
    · exact ⟨30, by show CellHyp cell30 t a; unfold CellHyp cell30; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (9 / 100 : ℝ) with ha | ha
    · exact ⟨22, by show CellHyp cell22 t a; unfold CellHyp cell22; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (1 / 10 : ℝ) with ha | ha
    · exact ⟨23, by show CellHyp cell23 t a; unfold CellHyp cell23; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (3 / 25 : ℝ) with ha | ha
    · exact ⟨24, by show CellHyp cell24 t a; unfold CellHyp cell24; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (4 / 25 : ℝ) with ha | ha
    · exact ⟨25, by show CellHyp cell25 t a; unfold CellHyp cell25; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (1 / 5 : ℝ) with ha | ha
    · exact ⟨26, by show CellHyp cell26 t a; unfold CellHyp cell26; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (3 / 10 : ℝ) with ha | ha
    · exact ⟨27, by show CellHyp cell27 t a; unfold CellHyp cell27; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    exact ⟨28, by show CellHyp cell28 t a; unfold CellHyp cell28; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
  rcases le_or_gt t (289 / 625 : ℝ) with ht4 | ht4
  · rcases le_or_gt a (1 / 25 : ℝ) with ha | ha
    · exact ⟨17, by show CellHyp cell17 t a; unfold CellHyp cell17; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (1 / 20 : ℝ) with ha | ha
    · exact ⟨18, by show CellHyp cell18 t a; unfold CellHyp cell18; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (3 / 50 : ℝ) with ha | ha
    · exact ⟨31, by show CellHyp cell31 t a; unfold CellHyp cell31; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (13 / 200 : ℝ) with ha | ha
    · exact ⟨19, by show CellHyp cell19 t a; unfold CellHyp cell19; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (7 / 100 : ℝ) with ha | ha
    · exact ⟨20, by show CellHyp cell20 t a; unfold CellHyp cell20; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (3 / 40 : ℝ) with ha | ha
    · exact ⟨21, by show CellHyp cell21 t a; unfold CellHyp cell21; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (2 / 25 : ℝ) with ha | ha
    · exact ⟨32, by show CellHyp cell32 t a; unfold CellHyp cell32; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (9 / 100 : ℝ) with ha | ha
    · exact ⟨22, by show CellHyp cell22 t a; unfold CellHyp cell22; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (1 / 10 : ℝ) with ha | ha
    · exact ⟨23, by show CellHyp cell23 t a; unfold CellHyp cell23; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (3 / 25 : ℝ) with ha | ha
    · exact ⟨24, by show CellHyp cell24 t a; unfold CellHyp cell24; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (4 / 25 : ℝ) with ha | ha
    · exact ⟨25, by show CellHyp cell25 t a; unfold CellHyp cell25; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (1 / 5 : ℝ) with ha | ha
    · exact ⟨26, by show CellHyp cell26 t a; unfold CellHyp cell26; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    rcases le_or_gt a (3 / 10 : ℝ) with ha | ha
    · exact ⟨27, by show CellHyp cell27 t a; unfold CellHyp cell27; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    exact ⟨28, by show CellHyp cell28 t a; unfold CellHyp cell28; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
  rcases le_or_gt a (1 / 25 : ℝ) with ha | ha
  · exact ⟨33, by show CellHyp cell33 t a; unfold CellHyp cell33; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
  rcases le_or_gt a (1 / 20 : ℝ) with ha | ha
  · exact ⟨34, by show CellHyp cell34 t a; unfold CellHyp cell34; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
  rcases le_or_gt a (3 / 50 : ℝ) with ha | ha
  · exact ⟨35, by show CellHyp cell35 t a; unfold CellHyp cell35; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
  rcases le_or_gt a (13 / 200 : ℝ) with ha | ha
  · exact ⟨36, by show CellHyp cell36 t a; unfold CellHyp cell36; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
  rcases le_or_gt a (7 / 100 : ℝ) with ha | ha
  · exact ⟨37, by show CellHyp cell37 t a; unfold CellHyp cell37; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
  rcases le_or_gt a (3 / 40 : ℝ) with ha | ha
  · exact ⟨38, by show CellHyp cell38 t a; unfold CellHyp cell38; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
  rcases le_or_gt a (2 / 25 : ℝ) with ha | ha
  · exact ⟨39, by show CellHyp cell39 t a; unfold CellHyp cell39; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
  rcases le_or_gt a (17 / 200 : ℝ) with ha | ha
  · exact ⟨40, by show CellHyp cell40 t a; unfold CellHyp cell40; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
  rcases le_or_gt a (9 / 100 : ℝ) with ha | ha
  · exact ⟨41, by show CellHyp cell41 t a; unfold CellHyp cell41; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
  rcases le_or_gt a (1 / 10 : ℝ) with ha | ha
  · exact ⟨42, by show CellHyp cell42 t a; unfold CellHyp cell42; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
  rcases le_or_gt a (3 / 25 : ℝ) with ha | ha
  · exact ⟨43, by show CellHyp cell43 t a; unfold CellHyp cell43; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
  rcases le_or_gt a (4 / 25 : ℝ) with ha | ha
  · exact ⟨44, by show CellHyp cell44 t a; unfold CellHyp cell44; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
  rcases le_or_gt a (1 / 5 : ℝ) with ha | ha
  · exact ⟨45, by show CellHyp cell45 t a; unfold CellHyp cell45; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
  rcases le_or_gt a (3 / 10 : ℝ) with ha | ha
  · exact ⟨46, by show CellHyp cell46 t a; unfold CellHyp cell46; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
  exact ⟨47, by show CellHyp cell47 t a; unfold CellHyp cell47; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩

end D4Packing.Capture.Files
