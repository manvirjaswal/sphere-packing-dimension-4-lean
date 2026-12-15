/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq25
import D4Packing.Flags.Volume.Main

/-!
# Theorem 2.4 and (1.2) from the finite check

Given `Ineq25Check`, the four inequalities (2.4)–(2.7) hold, and Proposition 2.8 gives Theorem 2.4
and then the volume inequality (1.2).
-/

namespace D4Packing.Scalar

open D4Packing.CellBounds D4Packing.PackingBounds

/-- **Theorem 2.4**: the statement `ThmFlags` holds, given `Ineq25Check`. -/
theorem thm_flags_of_check (h5 :
    Ineq25Check) : ThmFlags := D4Packing.VolumeBound.thmFlags_of_ineqs24to27 (signs_of_check h5)

/-- **(1.2)**: the statement `EqVolume` holds, given `Ineq25Check`. -/
theorem volume_of_check (h5 :
    Ineq25Check) : EqVolume := D4Packing.VolumeBound.eqVolume_of_ineqs24to27 (signs_of_check h5)

end D4Packing.Scalar
