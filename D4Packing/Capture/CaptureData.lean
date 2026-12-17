/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Capture.FromRows
import D4Packing.Capture.MidRangeCoeffs

/-!
# Proposition 5.3 from rational certificates

The rational class A and B checks give the certified rows and Proposition 5.3. The
fixed class A parameters are in `D4Packing.StatementData.Capture`.
-/

namespace D4Packing.Capture.Files

lemma capARow_of_data {P : RowP} (hs : 0 ≤ P.s) (h : ARowDataCheck P) : CapARowCheck P := by
  obtain ⟨q, d, rfl, hc⟩ := h
  exact ⟨d.toReal, checkA_of_coeff q d hs hc⟩

lemma capBRow_of_data {l u : ℚ} (h : ∃ d, CheckBC l u d) : CapBRowCheck (l : ℝ) (u : ℝ) := by
  obtain ⟨d, hc⟩ := h
  obtain ⟨b0, b1, b2, hb⟩ := checkB_of_coeff l u d hc
  exact ⟨d.toBData b0 b1 b2, hb⟩

/-- **Proposition 5.3**, from the rational certificates of class A and class B. -/
theorem prop_capture_of_data (hA : CapADataCheck) (hB : CapBDataCheck) : PropCapture := by
  have hs (k : Fin 48) : 0 ≤ (cellP k).s := by
    fin_cases k <;> change (0 : ℝ) ≤ 1 / 2000 <;> norm_num
  have b1 := capBRow_of_data hB.1
  have b2 := capBRow_of_data hB.2.1
  have b3 := capBRow_of_data hB.2.2
  push_cast at b1 b2 b3
  exact prop_capture_of_checks (fun k => capARow_of_data (hs k) (hA.1 k))
    (capARow_of_data (by norm_num [ladder1]) hA.2.1)
    (capARow_of_data (by norm_num [ladder2]) hA.2.2.1)
    (capARow_of_data (by norm_num [ladder3]) hA.2.2.2) b1 b2 b3

end D4Packing.Capture.Files
