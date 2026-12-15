/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Hypotheses.Counts
import D4Packing.Density.Union
import D4Packing.ContactPropagation.Corollary
import D4Packing.ContactFrames.CapHalf
import D4Packing.Lattice.Shell.Orthogonal
import D4Packing.PeriodicEquality.Unique

/-!
# The hypotheses of the main theorems, and their first consequences

`CertificateChecks` gathers the certificate checks of the paper: the sign test of (2.5) and the
checks of Sections 3, 5 and 6. From them, the two Tammes values and the zonal identity, this file
proves Proposition 5.2 with Proposition 5.3, Corollary 1.3, and Theorem 1.1 in its named form.
`D4Packing/Main.lean` supplies the zonal identity, which is proved in
`D4Packing/Zonal/Identity.lean`.
-/

namespace D4Packing.Hypotheses

open D4Packing.PackingBounds

/-- The certificate checks of the paper, one field per part of the proof. -/
structure CertificateChecks : Prop where
  /-- (2.5): the sign test of Section A.5 at order `ν = 42`, as the certificate package's program
  runs it.
  -/
  scalar : D4Packing.Scalar.Ineq25Check
  /-- The checks of Propositions 3.5, 3.7 and 3.8. -/
  reduction : ReductionChecks
  /-- The checks behind Lemma 5.8. -/
  pole : PoleChecks
  /-- The certificates of the 51 cases. -/
  cases : CaseChecks

/-- Proposition 5.2 and Proposition 5.3, in the coordinates of the contact frame, from the
pole checks and the zonal identity. -/
theorem stability (p : PoleChecks) (z : D4Packing.SlicePolynomials.ZonalIdentity) :
    D4Packing.Rigidity.ThmK5015 ∧ D4Packing.Rigidity.PropCapture :=
  ⟨D4Packing.Rigidity.ToCapture.thm_k5015_of
    (D4Packing.Capture.Files.thm_k5015_from_checks p.captureA p.captureB p.cover26 p.cover18 p.tri9
      p.tri10 p.tri11 p.boxes p.lines p.exclusions z p.lo p.hi p.top),
   D4Packing.Rigidity.ToCapture.prop_capture_of
    (D4Packing.Capture.Files.prop_capture_of_data p.captureA p.captureB)⟩

/-- Corollary 1.3 from the pole checks and the zonal identity. -/
theorem contacts (p : PoleChecks) (z : D4Packing.SlicePolynomials.ZonalIdentity) :
    D4Packing.PeriodicEquality.CorContacts :=
  let h := stability p z
  cor_contacts D4_shell_span D4B_shell (frame_of_cap_half h.1 h.2)

/-- Theorem 1.1 in its named form. The bound comes from Corollary 2.10 and Theorem 1.4
(`density_le_union`), as in the paper's proof of Theorem 1.1; the attainment is the density of
`√2D₄` (`D4_density`). -/
theorem theorem_1_1 (a : CertificateChecks) (b : D4Packing.Radial.TammesValues)
    (z : D4Packing.SlicePolynomials.ZonalIdentity) : DensityBound ∧ DensityAttained :=
  let i := inputs a.reduction a.pole a.cases b z
  ⟨density_le_union a.scalar (thm_count i.1 i.2.1 i.2.2.1 i.2.2.2), D4_density⟩

end D4Packing.Hypotheses
