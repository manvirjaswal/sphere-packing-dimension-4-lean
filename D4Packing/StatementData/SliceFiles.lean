/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
module

@[expose] public section

/-! # Slice certificate files -/

set_option maxRecDepth 4096

section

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

end D4Packing.Capture.Files

end
