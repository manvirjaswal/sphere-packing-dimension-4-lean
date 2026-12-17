/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Reduction.Cap.Grid

/-! # Subtree checks for `1` terms -/

namespace D4Packing.CapLemma

set_option maxHeartbeats 0 in
theorem capTree1Branch1_ok :
    check 1
      .top
      (fun _ => Lg)
      (fun _ => Bg) = true := by decide +kernel

end D4Packing.CapLemma
