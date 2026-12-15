/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Capture.LowRangeFileDecode
import D4Packing.Capture.LowRange

/-!
# The check of a class A file

A class A identity of the proof of Proposition 5.3 read from the literal text of its file: the file
decodes to rational parameters and coefficients, and these, cast to the reals, pass `CheckA`.
-/

namespace D4Packing.Capture.Files

/-- The coefficients of a class A identity, cast from `ℚ` to `ℝ`. -/
noncomputable def RowDataQ.toReal (d : RowDataQ) : RowData where
  prods := d.prods.map fun x => (x.1, x.2.1, (x.2.2 : ℝ))
  zs := d.zs.map fun z => (z.1, z.2.1, fun i j => (z.2.2 i j : ℝ))
  cs := d.cs.map fun w => (w.1, w.2.1, (w.2.2 : ℝ))
  links := d.links.map fun l => (l.1, l.2.1, (l.2.2 : ℝ))

/-- The parameters of a class A identity, cast from `ℚ` to `ℝ`. -/
noncomputable def RowPQ.toReal (q : RowPQ) : RowP :=
  { rho := q.rho, a_lo := q.a_lo, a_hi := q.a_hi, t_lo := q.t_lo, defect_max := q.defect_max,
    sigma_max := q.sigma_max, gamma := q.gamma, s := q.s }

end D4Packing.Capture.Files
