/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.LemmaE1c.VertexComparison
import D4Packing.Cases.Pairs.Pair2624Explicit

/-!
# Theorem 6.12

Theorem 6.12 (`thm_cases_of_certs`) from the certificates in explicit form, the Tammes values, the
checks of Propositions 3.5 and 3.7, and Lemma 5.8 restricted; the vertex comparisons of Lemma E.1
(c) are theorems (`vertex23_all`).
-/

namespace D4Packing.CasePairsData

open D4Packing.PackingBounds Real D4Packing.Cases D4Packing.CasePairs

/-- For each rung of Lemma E.1 (c) (Table 3, 23 inner points), a certificate in explicit form for
the system of Lemma 6.3 with windows `[2, 2.11525]` and `[2.115246, R_m]` and steps `d_m` and
`d_m/0.56`. -/
def Cert23StepsF : Prop :=
  ∀ r ∈ rungs23d, StepCertF (cls2 (n := 23 + (r.1 + 2)) 23) (f2 2 2.115246) (f2 2.11525 r.2.1)
    (f2 r.2.2.2 (r.2.2.2 / 0.56))

theorem cert23F_of (C : Cert23StepsF) : Cert23F := fun r hr => ⟨C r hr, vertex23_all r hr⟩

/-- **Theorem 6.12.** Let `(n, N)` be one of the 51 pairs of Theorem 3.1, and let `Y` be a set of
`n` points of `ℝ⁴` with norms in `[2, ζ)` and mutual distances at least `2`, of which `N` are inner.
Then `Σ_{y ∈ Y} K₁(|y|) < 24`. (The conclusion is `ThmCases`. The hypotheses are the Tammes values
(`TammesValues`, used by Lemmas C.4 and C.5), the checks of Propositions 3.5 and 3.7 (`NearCheck`,
`MixedACheck`, `MixedBCheck`), Lemma 5.8 restricted to first 24 norms at most `2.11525`
(`LemStabpoleRestricted`), the certificates of the pairs in explicit form (`MarkedData`, and
`MarkedData2` for rows 2–13 of Table 4), and the certificates of Propositions E.4 (`RadCert3121`)
and E.5 (`LevelCert2920`).) -/
theorem thm_cases_of_certs (hT : D4Packing.Radial.TammesValues)
    (hnear : D4Packing.Reduction.NearCheck)
    (hB : D4Packing.Reduction.MixedACheck) (hC : D4Packing.Reduction.MixedBCheck)
        (hstab : LemStabpoleRestricted)
    (C2302 : Cert2302F) (C241 : Cert241F) (C25i : Cert25iF) (C2725 : Cert2725F) (C2724 : Cert2724F)
    (CL21 : CertLadder21F) (CL22 : CertLadder22F) (C22 : Cert22F) (C23 : Cert23StepsF)
    (Cstd : ∀ n N, (n, N) ∈ stdPairs → CertStdF n N)
    (C2824 : Cert2824F) (C2720 : Cert2720F) (C2820 : Cert2820F) (CR : RadCert3121)
        (CLv : LevelCert2920)
    (C2624 : Cert2624F2) : ThmCases :=
  thm_cases_doneF2 hT hnear hB hC hstab C2302 C241 C25i C2725 C2724 CL21 CL22 C22
      (cert23F_of C23) Cstd C2824 C2720
    C2820 CR CLv C2624

end D4Packing.CasePairsData
