/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Reduction.Cap.CapData
import D4Packing.Reduction.Cap.TreeProof.Split
import D4Packing.Reduction.Cap.TreeProof.Tree1Batch1

/-! # The cap check for `1` terms -/

namespace D4Packing.CapLemma

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem capTree1_ok : check 1 (capTree 1) (fun _ => Lg) (fun _ => Bg) = true :=
  capTree1Branch1_ok

end D4Packing.CapLemma
