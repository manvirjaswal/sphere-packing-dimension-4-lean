/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Hypotheses.Pole
import D4Packing.Cases.Pairs.Theorem612
import D4Packing.Reduction.Main
import D4Packing.Counts.Count

/-!
# The certificate checks of Sections 3 and 6

The checks of the reduction (Propositions 3.5, 3.7 and 3.8) and the certificates of the 51 cases
(Section 6 and Appendix E), as hypotheses, and the four statements from which Theorem 1.4 is proved:
Proposition 3.5, Proposition 3.7, Proposition 3.8 and Theorem 6.12.
-/

namespace D4Packing.Hypotheses

open D4Packing D4Packing.CasePairs D4Packing.CasePairsData

/-- Theorem 6.12 from the case certificates, the reduction checks, Lemma 5.8 (from the pole checks
and the zonal identity) and the two Tammes values. -/
theorem thm_cases (r : ReductionChecks) (p : PoleChecks) (c : CaseChecks) (t : Radial.TammesValues)
    (z : D4Packing.SlicePolynomials.ZonalIdentity) : PackingBounds.ThmCases :=
  thm_cases_of_certs t r.near r.mixedA r.mixedB (stabpole p z)
    c.c2302 c.c241 c.c25i c.c2725 c.c2724 c.ladder21 c.ladder22 c.c22 c.steps23
    c.ordinary c.c2824 c.c2720 c.c2820 c.radial c.level c.c2624

/-- The four statements from which Theorem 1.4 is proved: Propositions 3.5, 3.7, 3.8 and Theorem
6.12. -/
theorem inputs (r : ReductionChecks) (p : PoleChecks) (c : CaseChecks) (t : Radial.TammesValues)
    (z : D4Packing.SlicePolynomials.ZonalIdentity) :
    PackingBounds.PropNear ∧ PackingBounds.PropMixed ∧ PackingBounds.Prop33 ∧
      PackingBounds.ThmCases :=
  ⟨Reduction.propNear_of_checks r.near, Reduction.propMixed_of_checks r.mixedA r.mixedB,
    Reduction.prop33_of_checks r.mixedA r.thirtyThree, thm_cases r p c t z⟩

end D4Packing.Hypotheses
