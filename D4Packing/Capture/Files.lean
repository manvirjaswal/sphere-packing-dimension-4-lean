/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Capture.Semantic

/-!
# Proposition 5.7 from its three certificate files

The three `SliceFileCheck` hypotheses and the zonal identity imply Proposition 5.7
with the exact certificate bounds. The file texts are read in
`D4Packing.StatementData.SliceFiles`.
-/

namespace D4Packing.Capture.Files

/-- **Proposition 5.7**, with the exact values `V_CERT` of the three certificates in place of `V`,
from the checks of the three certificate files against the program file and the zonal identity on
the program's polynomials (`ZonalFilesAgree`). -/
theorem prop_slices_vcert_of_files (hZ : D4Packing.SlicePolynomials.ZonalFilesAgree)
    (hlo : SliceFileCheck fileProg fileCertLo (17 / 5) Vlo)
    (hhi : SliceFileCheck fileProg fileCertHi (89 / 10) Vhi)
    (htop : SliceFileCheck fileProg fileCertTop (154 / 5) Vtop) : PropSlicesVcert := by
  obtain ⟨Clo, plo, vlo, clo, klo⟩ := sem_of_file hZ hlo
  obtain ⟨Chi, phi, vhi, chi, khi⟩ := sem_of_file hZ hhi
  obtain ⟨Ctop, ptop, vtop, ctop, ktop⟩ := sem_of_file hZ htop
  exact prop_slices_vcert_of_checks Clo Chi Ctop plo vlo phi vhi ptop vtop clo chi ctop klo khi ktop

end D4Packing.Capture.Files
