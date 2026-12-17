/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Reduction.Cap.CapData
import D4Packing.Reduction.Cap.TreeProof.Split
import D4Packing.Reduction.Cap.TreeProof.Tree5Batch1
import D4Packing.Reduction.Cap.TreeProof.Tree5Batch2

/-! # The cap check for `5` terms -/

namespace D4Packing.CapLemma

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem capTree5_ok : check 5 (capTree 5) (fun _ => Lg) (fun _ => Bg) = true :=
  (check_split_ok (by decide)
    capTree5Branch1_ok
    (check_split_ok (by decide)
      (check_split_ok (by decide)
        capTree5Branch2_ok
        capTree5Branch3_ok)
      (check_split_ok (by decide)
        (check_split_ok (by decide)
          capTree5Branch4_ok
          capTree5Branch5_ok)
        capTree5Branch6_ok)))

end D4Packing.CapLemma
