/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Reduction.Cap.CapData
import D4Packing.Reduction.Cap.TreeProof.Split
import D4Packing.Reduction.Cap.TreeProof.Tree3Batch1

/-! # The cap check for `3` terms -/

namespace D4Packing.CapLemma

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem capTree3_ok : check 3 (capTree 3) (fun _ => Lg) (fun _ => Bg) = true :=
  (check_split_ok (by decide)
    capTree3Branch1_ok
    (check_split_ok (by decide)
      capTree3Branch2_ok
      (check_split_ok (by decide)
        (check_split_ok (by decide)
          capTree3Branch3_ok
          capTree3Branch4_ok)
        capTree3Branch5_ok)))

end D4Packing.CapLemma
