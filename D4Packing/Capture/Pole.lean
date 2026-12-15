/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Capture.StabilityBound
import D4Packing.Capture.Coordinates

/-!
# Theorem 5.1 and Lemma 5.8 from the checks

Theorem 5.1 follows from Propositions 5.2 and 5.3, and Lemma 5.8 from it and Lemma 5.9, so both rest
on the same checks as Proposition 5.2.
-/

namespace D4Packing.Capture.Files

/-- **Theorem 5.1**, in the form `ThmNear24`, from the checks of `thm_k5015_from_checks`, through
Propositions 5.2 and 5.3. -/
theorem thm_near24_from_checks (hA : CapADataCheck) (hB : CapBDataCheck)
    (h26 : D4Packing.Bridge.C26CoverCheck) (h18 : D4Packing.Bridge.C18CoverCheck)
    (h9 : D4Packing.Bridge.TriM9Check) (h10 : D4Packing.Bridge.TriM10Check)
    (h11 : D4Packing.Bridge.TriM11Check)
    (hb : D4Packing.Bridge.BoxesCheck) (hl : D4Packing.Bridge.LineRowsCheck)
    (hx : D4Packing.Bridge.ExclChecks)
    (hZ : D4Packing.SlicePolynomials.ZonalIdentity)
    (hlo : SliceFileCoeff fileProg fileCertLo (17 / 5) 2)
    (hhi : SliceFileCoeff fileProg fileCertHi (89 / 10) (25 / 2))
    (htop : SliceFileCoeff fileProg fileCertTop (154 / 5) 150) : ThmNear24 :=
  D4Packing.Rigidity.ToCapture.thm_near24_of
    (thm_k5015_from_checks hA hB h26 h18 h9 h10 h11 hb hl hx hZ hlo hhi htop)
    (prop_capture_of_data hA hB)

/-- **Lemma 5.8**, from the checks of `thm_k5015_from_checks`: Propositions 5.2 and 5.3 give
Theorem 5.1, which with Lemma 5.9 gives Lemma 5.8. -/
theorem lem_stabpole_from_checks (hA : CapADataCheck) (hB : CapBDataCheck)
    (h26 : D4Packing.Bridge.C26CoverCheck) (h18 : D4Packing.Bridge.C18CoverCheck)
    (h9 : D4Packing.Bridge.TriM9Check) (h10 : D4Packing.Bridge.TriM10Check)
    (h11 : D4Packing.Bridge.TriM11Check)
    (hb : D4Packing.Bridge.BoxesCheck) (hl : D4Packing.Bridge.LineRowsCheck)
    (hx : D4Packing.Bridge.ExclChecks)
    (hZ : D4Packing.SlicePolynomials.ZonalIdentity)
    (hlo : SliceFileCoeff fileProg fileCertLo (17 / 5) 2)
    (hhi : SliceFileCoeff fileProg fileCertHi (89 / 10) (25 / 2))
    (htop : SliceFileCoeff fileProg fileCertTop (154 / 5) 150) : LemStabpole :=
  D4Packing.Rigidity.ToCapture.lem_stabpole_of
    (thm_k5015_from_checks hA hB h26 h18 h9 h10 h11 hb hl hx hZ hlo hhi htop)
    (prop_capture_of_data hA hB)

end D4Packing.Capture.Files
