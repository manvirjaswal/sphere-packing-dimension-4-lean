/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Reduction.Cap.CapData
import D4Packing.Reduction.Cap.TreeProof.Split
import D4Packing.Reduction.Cap.TreeProof.Tree7Batch1
import D4Packing.Reduction.Cap.TreeProof.Tree7Batch2
import D4Packing.Reduction.Cap.TreeProof.Tree7Batch3
import D4Packing.Reduction.Cap.TreeProof.Tree7Batch4
import D4Packing.Reduction.Cap.TreeProof.Tree7Batch5

/-! # The cap check for `7` terms -/

namespace D4Packing.CapLemma

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem capTree7_ok : check 7 (capTree 7) (fun _ => Lg) (fun _ => Bg) = true :=
  (check_split_ok (by decide)
    capTree7Branch1_ok
    (check_split_ok (by decide)
      (check_split_ok (by decide)
        (check_split_ok (by decide)
          capTree7Branch2_ok
          (check_split_ok (by decide)
            (check_split_ok (by decide)
              capTree7Branch3_ok
              capTree7Branch4_ok)
            (check_split_ok (by decide)
              (check_split_ok (by decide)
                capTree7Branch5_ok
                capTree7Branch6_ok)
              capTree7Branch7_ok)))
        (check_split_ok (by decide)
          capTree7Branch8_ok
          (check_split_ok (by decide)
            (check_split_ok (by decide)
              capTree7Branch9_ok
              capTree7Branch10_ok)
            capTree7Branch11_ok)))
      (check_split_ok (by decide)
        (check_split_ok (by decide)
          (check_split_ok (by decide)
            (check_split_ok (by decide)
              capTree7Branch12_ok
              (check_split_ok (by decide)
                capTree7Branch13_ok
                capTree7Branch14_ok))
            capTree7Branch15_ok)
          (check_split_ok (by decide)
            (check_split_ok (by decide)
              (check_split_ok (by decide)
                (check_split_ok (by decide)
                  capTree7Branch16_ok
                  capTree7Branch17_ok)
                capTree7Branch18_ok)
              capTree7Branch19_ok)
            capTree7Branch20_ok))
        capTree7Branch21_ok)))

end D4Packing.CapLemma
