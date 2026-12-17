/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementData.BridgeBoxes

/-!
# Symmetry and diagonal of the four patterns at `18/100`

The table `class18` for Lemma D.6 is in `D4Packing.StatementData.BridgeBoxes`. Its
entries are twice the entries of the patterns, so the diagonal is `2`.
-/

namespace D4Packing.Bridge


set_option maxRecDepth 100000 in
theorem class18_symm : ∀ c i j, class18 c i j = class18 c j i := by decide

set_option maxRecDepth 100000 in
theorem class18_diag : ∀ c i, class18 c i i = 2 := by decide

end D4Packing.Bridge
