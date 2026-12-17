/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Reduction.Cap.CapData
import D4Packing.Reduction.Cap.TreeProof.Split
import D4Packing.Reduction.Cap.TreeProof.Tree6Batch1
import D4Packing.Reduction.Cap.TreeProof.Tree6Batch2
import D4Packing.Reduction.Cap.TreeProof.Tree6Batch3

/-! # The cap check for `6` terms -/

namespace D4Packing.CapLemma

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem capTree6_ok : check 6 (capTree 6) (fun _ => Lg) (fun _ => Bg) = true :=
  (check_split_ok (by decide)
    capTree6Branch1_ok
    (check_split_ok (by decide)
      (check_split_ok (by decide)
        (check_split_ok (by decide)
          capTree6Branch2_ok
          (check_split_ok (by decide)
            capTree6Branch3_ok
            (check_split_ok (by decide)
              capTree6Branch4_ok
              capTree6Branch5_ok)))
        (check_split_ok (by decide)
          capTree6Branch6_ok
          (check_split_ok (by decide)
            capTree6Branch7_ok
            capTree6Branch8_ok)))
      (check_split_ok (by decide)
        (check_split_ok (by decide)
          (check_split_ok (by decide)
            (check_split_ok (by decide)
              capTree6Branch9_ok
              capTree6Branch10_ok)
            capTree6Branch11_ok)
          (check_split_ok (by decide)
            (check_split_ok (by decide)
              capTree6Branch12_ok
              capTree6Branch13_ok)
            capTree6Branch14_ok))
        capTree6Branch15_ok)))

end D4Packing.CapLemma
