/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.FromCertificates
import D4Packing.Cases.Pairs.Pair2624

/-!
# Theorem 6.12 from the certificates of every pair

Theorem 6.12 (`thm_cases_done`) from the checks of Section 3, Lemma 5.8 restricted and the
certificates of every pair, `(26,24)` included; `ExplicitCertificates.lean` restates it with every
certificate in explicit form.
-/

namespace D4Packing.CasePairs

open D4Packing.PackingBounds

/-- Theorem 6.12 from the checks of Section 3 (`NearCheck`, `MixedACheck`, `MixedBCheck`, which give
Propositions 3.5 and 3.7), Lemma 5.8 restricted, the certificates of the pairs (`MarkedConditions`
on the data of each), and the certificates of Propositions E.4 (`RadCert3121`) and E.5
(`LevelCert2920`); the conditions `MarkedConditions` quantify over the solutions of the system, and
`ExplicitCertificates.lean` states them on the data alone. -/
theorem thm_cases_done (hnear : D4Packing.Reduction.NearCheck)
    (hB : D4Packing.Reduction.MixedACheck)
    (hC : D4Packing.Reduction.MixedBCheck) (hstab : LemStabpoleRestricted)
    (C2302 : Cert2302) (C241 : Cert241) (C25i : Cert25i) (C2725 : Cert2725) (C2724 : Cert2724)
    (CL21 : CertLadder21) (CL22 : CertLadder22) (C22 : Cert22) (C23 : Cert23)
    (Cstd : ∀ n N, (n, N) ∈ stdPairs → CertStd n N)
    (C2824 : Cert2824) (C2720 : Cert2720) (C2820 : Cert2820) (CR : RadCert3121)
        (CLv : LevelCert2920)
    (C2624 : Cert2624) : ThmCases :=
  thm_cases_assembly lemChord (D4Packing.Reduction.propMixed_of_checks hB hC) hstab
      (check2302_of C2302)
    (check241_of C241) (fun e he => not_pole_of_cert (C2624.pA e he))
    (check25i_of C25i) (check2725_of C2725) (check2724_of C2724) (checkLadder21_of CL21)
    (fun n N h => stdCheck_of (Cstd n N h))
    (rest_pairs_closed (D4Packing.Reduction.propNear_of_checks hnear) C2302 C22 CL22 C23 C2824 C2720
        C2820 CR CLv
      (pair_26_24 hstab C2624 (check241_of C241)))

end D4Packing.CasePairs
