/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Capture.LowRangeParams
import D4Packing.Capture.RowConclusions
import D4Packing.Capture.Capture

/-!
# The class A conclusions of Proposition 5.3

From the checks of the class A identities (Section D.6, the range `t_σ(W) ≤ 49/100`): the 48
identities on cells exclude `9/25 ≤ t ≤ 49/100`, and the three along `ρ = 3/5, 9/20, 3/10` give
`t ≤ (3/5)² ⇒ t ≤ (9/20)² ⇒ t ≤ (3/10)² ⇒ t < 0.0598`.
-/

open Finset

namespace D4Packing.Capture.Files

/-- Some coefficients of a class A identity with parameters `P` pass the check `CheckA`. -/
def CapARowCheck (P : RowP) : Prop := ∃ D, CheckA P D

/-- On each of the 48 cells the bound `γ + ŝ(1 + ρ² + ρ⁴)` of its identity is below the lower end of
`t`, so the identity excludes the cell. -/
lemma cell_bounds (k : Fin 48) :
    (cellP k).gamma + (cellP k).s * (1 + (cellP k).rho ^ 2 + ((cellP k).rho ^ 2) ^ 2) <
    (cellP k).t_lo := by
  fin_cases k <;> simp only [cellP] <;> norm_num [cell0, cell1, cell2, cell3, cell4, cell5, cell6,
      cell7, cell8, cell9, cell10, cell11, cell12, cell13, cell14, cell15, cell16, cell17, cell18,
      cell19, cell20, cell21, cell22, cell23, cell24, cell25, cell26, cell27, cell28, cell29,
      cell30, cell31, cell32, cell33, cell34, cell35, cell36, cell37, cell38, cell39, cell40,
      cell41, cell42, cell43, cell44, cell45, cell46, cell47]

lemma T_le_24 (e : Fin 24 → E4) (he : Config e) : T (yOf e) ≤ 24 * ‖e 0‖ ^ 2 := by
  unfold T
  have : ∑ i, (yOf e).al i ≤ ∑ _i : Fin 24, (yOf e).al 0 := Finset.sum_le_sum fun i _ => he.amax i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  push_cast at this
  exact this

/-- The 48 class A identities on cells, with the test that the cells cover the range, exclude
`9/25 ≤ t_σ(W) ≤ 49/100`. -/
theorem capA_cells (hc : ∀ k, CapARowCheck (cellP k)) : CapACellsConcl := by
  rintro W σ hW ⟨h1, h2⟩
  obtain ⟨e, he, hT⟩ := config_of W σ hW
  rw [← hT] at h1 h2
  obtain ⟨k, hk⟩ := cover _ _ h1 h2 (T_le_24 e he) (al0_le_T e)
  obtain ⟨D, C⟩ := hc k
  exact cell_empty (cellP k) D C (cell_bounds k) e he ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2⟩

/-- The class A identity along `ρ = 3/5`. -/
theorem capA_ladder1 (hc : CapARowCheck ladder1) : CapALadderConcl (3 / 5) (9 / 20) := by
  intro W σ hW ht
  obtain ⟨D, C⟩ := hc
  have h := ladder_sound ladder1 D C (by norm_num [ladder1]) (by norm_num [ladder1])
    (by norm_num [ladder1])
    W σ hW (by show tsig W σ ≤ (3 / 5 : ℝ) ^ 2; exact ht)
  have hb : ladder1.gamma + ladder1.s * (1 + ladder1.rho ^ 2 + (ladder1.rho ^ 2) ^ 2) ≤
      (9 / 20 : ℝ) ^ 2 := by
    norm_num [ladder1]
  linarith

/-- The class A identity along `ρ = 9/20`. -/
theorem capA_ladder2 (hc : CapARowCheck ladder2) : CapALadderConcl (9 / 20) (3 / 10) := by
  intro W σ hW ht
  obtain ⟨D, C⟩ := hc
  have h := ladder_sound ladder2 D C (by norm_num [ladder2]) (by norm_num [ladder2])
    (by norm_num [ladder2])
    W σ hW (by show tsig W σ ≤ (9 / 20 : ℝ) ^ 2; exact ht)
  have hb : ladder2.gamma + ladder2.s * (1 + ladder2.rho ^ 2 + (ladder2.rho ^ 2) ^ 2) ≤
      (3 / 10 : ℝ) ^ 2 := by
    norm_num [ladder2]
  linarith

/-- The class A identity along `ρ = 3/10`, which gives `t ≤ 29878424933/(5·10¹¹) < 0.0598`. -/
theorem capA_ladder3 (hc : CapARowCheck ladder3) : CapALastLadderConcl := by
  intro W σ hW ht
  obtain ⟨D, C⟩ := hc
  have h := ladder_sound ladder3 D C (by norm_num [ladder3]) (by norm_num [ladder3])
    (by norm_num [ladder3])
    W σ hW (by show tsig W σ ≤ (3 / 10 : ℝ) ^ 2; exact ht)
  have hb : ladder3.gamma + ladder3.s * (1 + ladder3.rho ^ 2 + (ladder3.rho ^ 2) ^ 2) =
      29878424933 / 500000000000 := by
    norm_num [ladder3]
  have : (29878424933 / 500000000000 : ℝ) < 598 / 10000 := by norm_num
  linarith

/-- **Proposition 5.3**, from the checks of the 51 class A identities and the conclusions of the
three class B certificates. -/
theorem prop_capture_of_checksA (hc : ∀ k, CapARowCheck (cellP k)) (h1 : CapARowCheck ladder1)
    (h2 : CapARowCheck ladder2) (h3 : CapARowCheck ladder3)
    (b1 : CapBRowConcl (49 / 100) (1521 / 2500)) (b2 : CapBRowConcl (1521 / 2500) (289 / 400))
    (b3 : CapBRowConcl (289 / 400) (3 / 4)) : PropCapture :=
  prop_capture_of_rows ⟨b1, b2, b3, capA_cells hc, capA_ladder1 h1, capA_ladder2 h2,
      capA_ladder3 h3⟩

end D4Packing.Capture.Files
