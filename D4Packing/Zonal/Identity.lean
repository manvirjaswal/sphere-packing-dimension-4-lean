/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Zonal.Batch057

/-!
# The zonal identity

`complete` lists the key `(0,0,0,0)` and the keys of the 58 batches, and `checkedAll` collects
their blocks. Since `complete` is the list of the keys of the zonal table (a kernel computation),
this proves `ZonalIdentity` and the zonal identity `zonalAgrees : ZonalAgrees pFile`: the deposit's
490 zonal polynomials, taken from [BBMB26], agree by the evaluation rule with the zonal polynomials
of [dLLdMK24, §3.3], as the last paragraph of the proof of Proposition 5.7 states (Section D.6).
-/

namespace D4Packing.Zonal
open Checked
set_option maxRecDepth 500000
set_option maxHeartbeats 80000000

/-- The key `(0,0,0,0)` followed by the keys of the 58 batches. -/
def complete : List Key := ⟨0,0,0,0⟩ :: (ks0 ++ (ks1 ++ (ks2 ++ (ks3 ++ (ks4 ++ (ks5 ++ (ks6 ++
    (ks7 ++ (ks8 ++ (ks9 ++ (ks10 ++ (ks11 ++ (ks12 ++ (ks13 ++ (ks14 ++ (ks15 ++ (ks16 ++ (ks17 ++
    (ks18 ++ (ks19 ++ (ks20 ++ (ks21 ++ (ks22 ++ (ks23 ++ (ks24 ++ (ks25 ++ (ks26 ++ (ks27 ++
    (ks28 ++ (ks29 ++ (ks30 ++ (ks31 ++ (ks32 ++ (ks33 ++ (ks34 ++ (ks35 ++ (ks36 ++ (ks37 ++
    (ks38 ++ (ks39 ++ (ks40 ++ (ks41 ++ (ks42 ++ (ks43 ++ (ks44 ++ (ks45 ++ (ks46 ++ (ks47 ++
    (ks48 ++ (ks49 ++ (ks50 ++ (ks51 ++ (ks52 ++ (ks53 ++ (ks54 ++ (ks55 ++ (ks56 ++
    (ks57))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem checkedAll : GroupOK complete :=
  .cons existing (.app group0 (.app group1 (.app group2 (.app group3 (.app group4 (.app group5
      (.app group6 (.app group7 (.app group8 (.app group9 (.app group10 (.app group11 (.app group12
      (.app group13 (.app group14 (.app group15 (.app group16 (.app group17 (.app group18
      (.app group19 (.app group20 (.app group21 (.app group22 (.app group23 (.app group24
      (.app group25 (.app group26 (.app group27 (.app group28 (.app group29 (.app group30
      (.app group31 (.app group32 (.app group33 (.app group34 (.app group35 (.app group36
      (.app group37 (.app group38 (.app group39 (.app group40 (.app group41 (.app group42
      (.app group43 (.app group44 (.app group45 (.app group46 (.app group47 (.app group48
      (.app group49 (.app group50 (.app group51 (.app group52 (.app group53 (.app group54
      (.app group55 (.app group56 group57)))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/-- The zonal identity at every block other than `(0,0,0,0)`. -/
theorem ZonalIdentity : D4Packing.SlicePolynomials.ZonalIdentity :=
  cover checkedAll (by decide +kernel)

/-- The zonal identity for the deposit's 490 zonal polynomials: the check "in exact arithmetic" of
the last paragraph of the proof of Proposition 5.7 (Section D.6), for the zonal polynomials. -/
theorem zonalAgrees : D4Packing.SliceKernel.ZonalAgrees D4Packing.SlicePolynomials.pFile :=
  D4Packing.SlicePolynomials.zonalAgrees_of_zonalIdentity ZonalIdentity

end D4Packing.Zonal
