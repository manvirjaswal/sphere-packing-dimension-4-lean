/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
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

/-- The checks of the reduction of Section 3. -/
structure ReductionChecks : Prop where
  /-- Proposition 3.5: for each of its five rows `(m, R)`, data satisfying the hypotheses of Lemma
  3.4 with `c + m·max{β₀, β₁} < 24`. -/
  near : Reduction.NearCheck
  /-- Proposition 3.7 (a): for the rows `(25, 1.021)`, `(26, 1.070)`, `(27, 1.100)`, data passing
  the one-point, pair and triple tests of Appendix B with the choices of part (a) and `c + nβ < 24`.
  -/
  mixedA : Reduction.MixedACheck
  /-- Proposition 3.7 (b): for the five rows `(n, n₀, 1.32)`, data passing the same tests with the
  choices of part (b) and `c + n₀β₀ + (n − n₀)β₁ + εn(n − 1) < 24`. -/
  mixedB : Reduction.MixedBCheck
  /-- Proposition 3.8: the matrices and the bounds of its proof (`c < 37.09697`, the two quadruples
  for `B_μ`). -/
  thirtyThree : Reduction.ThirtyThreeCheck

/-- The certificates of the 51 cases of Theorem 6.12. Each field asserts that a system of Theorem
4.5 (or of a step, ladder, pole, radial or level form of it) has a certificate with the printed
windows and constants. -/
structure CaseChecks : Prop where
  /-- Lemma 6.6: the step certificate for 23 inner and 2 outer points. -/
  c2302 : Cert2302F
  /-- Lemma 6.7 (a): the pole certificates of the first 24 slices of Table 2. -/
  c241 : Cert241F
  /-- Proposition 6.10, row (i): the pole certificate with `ū = 0.238282`, `a = 0.062951`,
  `b = 0.057504`, `R = 2.060`. -/
  c25i : Cert25iF
  /-- Proposition 6.1: the certificate of the pair (27,25). -/
  c2725 : Cert2725F
  /-- Proposition 6.2: the ten chord certificates of the pair (27,24). -/
  c2724 : Cert2724F
  /-- Lemma E.1 (a): the ladder for 21 inner points. -/
  ladder21 : CertLadder21F
  /-- Lemma E.1 (b): the ladder for 22 inner points. -/
  ladder22 : CertLadder22F
  /-- Section E.4: the three step certificates for 22 inner and 3, 4, 5 outer points. -/
  c22 : Cert22F
  /-- Lemma E.1 (c): the step certificate of each rung for 23 inner points. -/
  steps23 : Cert23StepsF
  /-- Section 6.1: the certificate of each of the 23 ordinary pairs of Table 1. -/
  ordinary : ∀ n N, (n, N) ∈ stdPairs → CertStdF n N
  /-- Section 6.1: the six chord certificates of the pair (28,24), for the least outer norm in
  `[2.115246, 2.16]`, `[2.16, 2.19]`, `[2.19, 2.22]`, `[2.22, 2.235]`, `[2.235, 2.25]` and above
  `2.25`. -/
  c2824 : Cert2824F
  /-- Section E.3: the two step certificates of the pair (27,20). -/
  c2720 : Cert2720F
  /-- Section E.3 (Table 5): the three step certificates of the pair (28,20). -/
  c2820 : Cert2820F
  /-- Proposition E.4: the certificate of the radial bound for the pair (31,21). -/
  radial : RadCert3121
  /-- Proposition E.5: the certificate of the level bound for the pair (29,20). -/
  level : LevelCert2920
  /-- Section E.2: the 13 rows of Table 4 and the pole certificates of the last 15 slices of Table
  2. -/
  c2624 : Cert2624F2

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
