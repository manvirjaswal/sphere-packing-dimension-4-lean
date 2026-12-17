/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Reduction.Cap.CapData
import D4Packing.Reduction.Cap.TreeProof.Split
import D4Packing.Reduction.Cap.TreeProof.Tree4Batch1
import D4Packing.Reduction.Cap.TreeProof.Tree4Batch2
import D4Packing.Reduction.Cap.TreeProof.Tree4Batch3
import D4Packing.Reduction.Cap.TreeProof.Tree4Batch4

/-! # The cap check for `4` terms -/

namespace D4Packing.CapLemma

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem capTree4_ok : check 4 (capTree 4) (fun _ => Lg) (fun _ => Bg) = true :=
  (check_split_ok (by decide)
    capTree4Branch1_ok
    (check_split_ok (by decide)
      (check_split_ok (by decide)
        (check_split_ok (by decide)
          (check_split_ok (by decide)
            capTree4Branch2_ok
            (check_split_ok (by decide)
              capTree4Branch3_ok
              (check_split_ok (by decide)
                capTree4Branch4_ok
                capTree4Branch5_ok)))
          (check_split_ok (by decide)
            capTree4Branch6_ok
            (check_split_ok (by decide)
              capTree4Branch7_ok
              capTree4Branch8_ok)))
        (check_split_ok (by decide)
          (check_split_ok (by decide)
            (check_split_ok (by decide)
              (check_split_ok (by decide)
                capTree4Branch9_ok
                (check_split_ok (by decide)
                  capTree4Branch10_ok
                  capTree4Branch11_ok))
              capTree4Branch12_ok)
            (check_split_ok (by decide)
              (check_split_ok (by decide)
                (check_split_ok (by decide)
                  capTree4Branch13_ok
                  capTree4Branch14_ok)
                capTree4Branch15_ok)
              capTree4Branch16_ok))
          capTree4Branch17_ok))
      capTree4Branch18_ok))

end D4Packing.CapLemma
