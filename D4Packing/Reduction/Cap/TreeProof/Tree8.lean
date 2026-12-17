/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Reduction.Cap.CapData
import D4Packing.Reduction.Cap.TreeProof.Split
import D4Packing.Reduction.Cap.TreeProof.Tree8Batch1
import D4Packing.Reduction.Cap.TreeProof.Tree8Batch2
import D4Packing.Reduction.Cap.TreeProof.Tree8Batch3
import D4Packing.Reduction.Cap.TreeProof.Tree8Batch4
import D4Packing.Reduction.Cap.TreeProof.Tree8Batch5
import D4Packing.Reduction.Cap.TreeProof.Tree8Batch6
import D4Packing.Reduction.Cap.TreeProof.Tree8Batch7

/-! # The cap check for `8` terms -/

namespace D4Packing.CapLemma

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem capTree8_ok : check 8 (capTree 8) (fun _ => Lg) (fun _ => Bg) = true :=
  (check_split_ok (by decide)
    capTree8Branch1_ok
    (check_split_ok (by decide)
      (check_split_ok (by decide)
        (check_split_ok (by decide)
          capTree8Branch2_ok
          (check_split_ok (by decide)
            (check_split_ok (by decide)
              capTree8Branch3_ok
              (check_split_ok (by decide)
                capTree8Branch4_ok
                (check_split_ok (by decide)
                  capTree8Branch5_ok
                  (check_split_ok (by decide)
                    capTree8Branch6_ok
                    capTree8Branch7_ok))))
            (check_split_ok (by decide)
              (check_split_ok (by decide)
                (check_split_ok (by decide)
                  capTree8Branch8_ok
                  (check_split_ok (by decide)
                    capTree8Branch9_ok
                    capTree8Branch10_ok))
                capTree8Branch11_ok)
              (check_split_ok (by decide)
                (check_split_ok (by decide)
                  capTree8Branch12_ok
                  capTree8Branch13_ok)
                capTree8Branch14_ok))))
        (check_split_ok (by decide)
          capTree8Branch15_ok
          (check_split_ok (by decide)
            (check_split_ok (by decide)
              (check_split_ok (by decide)
                capTree8Branch16_ok
                capTree8Branch17_ok)
              (check_split_ok (by decide)
                capTree8Branch18_ok
                capTree8Branch19_ok))
            capTree8Branch20_ok)))
      (check_split_ok (by decide)
        (check_split_ok (by decide)
          (check_split_ok (by decide)
            (check_split_ok (by decide)
              (check_split_ok (by decide)
                capTree8Branch21_ok
                capTree8Branch22_ok)
              (check_split_ok (by decide)
                (check_split_ok (by decide)
                  capTree8Branch23_ok
                  (check_split_ok (by decide)
                    capTree8Branch24_ok
                    capTree8Branch25_ok))
                (check_split_ok (by decide)
                  capTree8Branch26_ok
                  capTree8Branch27_ok)))
            capTree8Branch28_ok)
          (check_split_ok (by decide)
            (check_split_ok (by decide)
              (check_split_ok (by decide)
                (check_split_ok (by decide)
                  capTree8Branch29_ok
                  capTree8Branch30_ok)
                capTree8Branch31_ok)
              capTree8Branch32_ok)
            capTree8Branch33_ok))
        capTree8Branch34_ok)))

end D4Packing.CapLemma
