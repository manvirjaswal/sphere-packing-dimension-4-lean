/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Reduction.Cap.CapData
import D4Packing.Reduction.Cap.TreeProof.Split
import D4Packing.Reduction.Cap.TreeProof.Tree9Batch1
import D4Packing.Reduction.Cap.TreeProof.Tree9Batch2
import D4Packing.Reduction.Cap.TreeProof.Tree9Batch3
import D4Packing.Reduction.Cap.TreeProof.Tree9Batch4
import D4Packing.Reduction.Cap.TreeProof.Tree9Batch5
import D4Packing.Reduction.Cap.TreeProof.Tree9Batch6
import D4Packing.Reduction.Cap.TreeProof.Tree9Batch7
import D4Packing.Reduction.Cap.TreeProof.Tree9Batch8
import D4Packing.Reduction.Cap.TreeProof.Tree9Batch9
import D4Packing.Reduction.Cap.TreeProof.Tree9Batch10
import D4Packing.Reduction.Cap.TreeProof.Tree9Batch11
import D4Packing.Reduction.Cap.TreeProof.Tree9Batch12
import D4Packing.Reduction.Cap.TreeProof.Tree9Batch13

/-! # The cap check for `9` terms -/

namespace D4Packing.CapLemma

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem capTree9_ok : check 9 (capTree 9) (fun _ => Lg) (fun _ => Bg) = true :=
  (check_split_ok (by decide)
    (check_split_ok (by decide)
      capTree9Branch1_ok
      (check_split_ok (by decide)
        capTree9Branch2_ok
        (check_split_ok (by decide)
          capTree9Branch3_ok
          (check_split_ok (by decide)
            capTree9Branch4_ok
            capTree9Branch5_ok))))
    (check_split_ok (by decide)
      (check_split_ok (by decide)
        (check_split_ok (by decide)
          capTree9Branch6_ok
          (check_split_ok (by decide)
            (check_split_ok (by decide)
              capTree9Branch7_ok
              (check_split_ok (by decide)
                capTree9Branch8_ok
                (check_split_ok (by decide)
                  (check_split_ok (by decide)
                    capTree9Branch9_ok
                    (check_split_ok (by decide)
                      capTree9Branch10_ok
                      (check_split_ok (by decide)
                        capTree9Branch11_ok
                        (check_split_ok (by decide)
                          capTree9Branch12_ok
                          capTree9Branch13_ok))))
                  (check_split_ok (by decide)
                    capTree9Branch14_ok
                    (check_split_ok (by decide)
                      capTree9Branch15_ok
                      (check_split_ok (by decide)
                        (check_split_ok (by decide)
                          capTree9Branch16_ok
                          (check_split_ok (by decide)
                            capTree9Branch17_ok
                            capTree9Branch18_ok))
                        capTree9Branch19_ok))))))
            (check_split_ok (by decide)
              (check_split_ok (by decide)
                (check_split_ok (by decide)
                  capTree9Branch20_ok
                  (check_split_ok (by decide)
                    (check_split_ok (by decide)
                      capTree9Branch21_ok
                      capTree9Branch22_ok)
                    capTree9Branch23_ok))
                capTree9Branch24_ok)
              (check_split_ok (by decide)
                (check_split_ok (by decide)
                  (check_split_ok (by decide)
                    capTree9Branch25_ok
                    capTree9Branch26_ok)
                  (check_split_ok (by decide)
                    capTree9Branch27_ok
                    capTree9Branch28_ok))
                capTree9Branch29_ok))))
        (check_split_ok (by decide)
          capTree9Branch30_ok
          (check_split_ok (by decide)
            (check_split_ok (by decide)
              (check_split_ok (by decide)
                capTree9Branch31_ok
                capTree9Branch32_ok)
              (check_split_ok (by decide)
                (check_split_ok (by decide)
                  capTree9Branch33_ok
                  (check_split_ok (by decide)
                    capTree9Branch34_ok
                    capTree9Branch35_ok))
                capTree9Branch36_ok))
            capTree9Branch37_ok)))
      (check_split_ok (by decide)
        (check_split_ok (by decide)
          (check_split_ok (by decide)
            (check_split_ok (by decide)
              (check_split_ok (by decide)
                capTree9Branch38_ok
                (check_split_ok (by decide)
                  (check_split_ok (by decide)
                    capTree9Branch39_ok
                    capTree9Branch40_ok)
                  capTree9Branch41_ok))
              (check_split_ok (by decide)
                (check_split_ok (by decide)
                  (check_split_ok (by decide)
                    capTree9Branch42_ok
                    (check_split_ok (by decide)
                      capTree9Branch43_ok
                      (check_split_ok (by decide)
                        capTree9Branch44_ok
                        (check_split_ok (by decide)
                          capTree9Branch45_ok
                          (check_split_ok (by decide)
                            capTree9Branch46_ok
                            capTree9Branch47_ok)))))
                  (check_split_ok (by decide)
                    (check_split_ok (by decide)
                      capTree9Branch48_ok
                      capTree9Branch49_ok)
                    capTree9Branch50_ok))
                (check_split_ok (by decide)
                  (check_split_ok (by decide)
                    capTree9Branch51_ok
                    (check_split_ok (by decide)
                      capTree9Branch52_ok
                      capTree9Branch53_ok))
                  (check_split_ok (by decide)
                    capTree9Branch54_ok
                    capTree9Branch55_ok))))
            capTree9Branch56_ok)
          (check_split_ok (by decide)
            (check_split_ok (by decide)
              (check_split_ok (by decide)
                (check_split_ok (by decide)
                  (check_split_ok (by decide)
                    capTree9Branch57_ok
                    capTree9Branch58_ok)
                  (check_split_ok (by decide)
                    capTree9Branch59_ok
                    capTree9Branch60_ok))
                capTree9Branch61_ok)
              capTree9Branch62_ok)
            capTree9Branch63_ok))
        capTree9Branch64_ok)))

end D4Packing.CapLemma
