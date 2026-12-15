/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Capture.LowRangeConclusions
import D4Packing.Capture.MidRange

/-!
# Proposition 5.3 from the checks of its certificates

Proposition 5.3 from the checks of the 48 class A identities on cells, the three class A identities
along `ρ = 3/5, 9/20, 3/10`, and the three class B certificates (Section D.6). The files of this
folder call *class A* the identities of the range `t_σ(W) ≤ 49/100` of Section D.6 and *class B*
the certificates of the range `49/100 ≤ t_σ(W) ≤ 3/4`; the paper names them by these ranges.
-/

namespace D4Packing.Capture.Files

/-- Some class B certificate on `[T₀, T₁]` passes the check `CheckB`. -/
def CapBRowCheck (T0 T1 : ℝ) : Prop := ∃ D, CheckB T0 T1 D

/-- **Proposition 5.3**, from the checks `CheckA` of the 48 class A identities on cells and the
three along `ρ = 3/5, 9/20, 3/10`, and the checks `CheckB` of the three class B certificates on
`[49/100, 1521/2500]`, `[1521/2500, 289/400]` and `[289/400, 3/4]`. -/
theorem prop_capture_of_checks (hc : ∀ k, CapARowCheck (cellP k)) (h1 : CapARowCheck ladder1)
    (h2 : CapARowCheck ladder2) (h3 : CapARowCheck ladder3)
    (b1 : CapBRowCheck (49 / 100) (1521 / 2500)) (b2 : CapBRowCheck (1521 / 2500) (289 / 400))
    (b3 : CapBRowCheck (289 / 400) (3 / 4)) : PropCapture :=
  prop_capture_of_checksA hc h1 h2 h3 (capB_concl _ _ b1) (capB_concl _ _ b2) (capB_concl _ _ b3)

end D4Packing.Capture.Files
