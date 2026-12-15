/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Capture.FromRounding
import D4Packing.Bridge.FromChecks

/-!
# Proposition 5.2 from the checks

Proposition 5.2 from the certificates of Proposition 5.3, the eight checks of Proposition 5.5, the
zonal identity and the three certificates of Proposition 5.7, as in Section 5.3.
-/

namespace D4Packing.Capture.Files

/-- **Proposition 5.2**, from the data checks of Proposition 5.3, the eight checks of Proposition
5.5 (two of them the searches of Lemma D.6), the zonal identity and the checks of the three
certificates of Proposition 5.7. The bound of Lemma 5.6 is proved, not assumed. -/
theorem thm_k5015_from_checks (hA : CapADataCheck) (hB : CapBDataCheck)
    (h26 : D4Packing.Bridge.C26CoverCheck) (h18 : D4Packing.Bridge.C18CoverCheck)
    (h9 : D4Packing.Bridge.TriM9Check) (h10 : D4Packing.Bridge.TriM10Check)
    (h11 : D4Packing.Bridge.TriM11Check)
    (hb : D4Packing.Bridge.BoxesCheck) (hl : D4Packing.Bridge.LineRowsCheck)
    (hx : D4Packing.Bridge.ExclChecks)
    (hZ : D4Packing.SlicePolynomials.ZonalIdentity)
    (hlo : SliceFileCoeff fileProg fileCertLo (17 / 5) 2)
    (hhi : SliceFileCoeff fileProg fileCertHi (89 / 10) (25 / 2))
    (htop : SliceFileCoeff fileProg fileCertTop (154 / 5) 150) : ThmK5015 := by
  have hcap := D4Packing.Bridge.propCapture_of_C (prop_capture_of_data hA hB)
  exact thm_k5015_page (D4Packing.Bridge.thm_bridge_at_one_C_checks hcap h26 h18 h9
    h10 h11 hb hl hx)
    D4Packing.Bridge.lem_fmax_use_C (slices_of_data hZ hlo hhi htop)

end D4Packing.Capture.Files
