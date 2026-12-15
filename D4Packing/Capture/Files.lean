/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Capture.Semantic

/-!
# The files of the three certificates of Proposition 5.7

The literal text of the program file and of the three level-two certificate files, which the
checks of Proposition 5.7 read (`prop_slices_vcert_of_files`).
-/

namespace D4Packing.Capture.Files

/-- The program file `data/slices/programme.txt` (md5 2f00cf6471d232e986b1e3e54ad49680). -/
def fileProg : String := include_str "../../data/slices/programme.txt"

/-- The certificate file `data/slices/lo.txt` for `φ = 17/5`
(md5 24f1604ea7b1837ae9c9fbb0ce35e6e7). -/
def fileCertLo : String := include_str "../../data/slices/lo.txt"

/-- The certificate file `data/slices/hi.txt` for `φ = 89/10`
(md5 f46d30171e99d51510a63d3dbc60ed79). -/
def fileCertHi : String := include_str "../../data/slices/hi.txt"

/-- The certificate file `data/slices/top.txt` for `φ = 154/5`
(md5 9559ba849cfcb71d9d71fbbaa08cd961). -/
def fileCertTop : String := include_str "../../data/slices/top.txt"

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
