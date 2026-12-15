/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Capture.Statements

/-!
# What the certificates of Proposition 5.3 conclude

The conclusions of the class A identities and the class B certificates of the proof of Proposition
5.3 (Section D.6), for every `W`, `σ` with the hypotheses of Proposition 5.3. Each is the soundness
of a certificate applied to its check; Proposition 5.3 follows from them by comparing intervals
(`Capture.lean`).
-/

namespace D4Packing.Capture

/-- What a class B certificate concludes: no `W`, `σ` with the hypotheses of Proposition 5.3 has
`t_σ(W) ∈ [lo, hi]`. -/
def CapBRowConcl (lo hi : ℝ) : Prop :=
  ∀ W σ, CaptureHyp W σ → ¬ (lo ≤ tsig W σ ∧ tsig W σ ≤ hi)

/-- What the 48 class A identities on cells conclude, with the test that the cells cover the range:
they exclude `9/25 ≤ t_σ(W) ≤ 49/100`. -/
def CapACellsConcl : Prop :=
  ∀ W σ, CaptureHyp W σ → ¬ (9 / 25 ≤ tsig W σ ∧ tsig W σ ≤ 49 / 100)

/-- What a class A identity along `ρ` concludes: `t_σ(W) ≤ ρ²` implies `t_σ(W) ≤ ρ'²`. -/
def CapALadderConcl (ρ ρ' : ℝ) : Prop :=
  ∀ W σ, CaptureHyp W σ → tsig W σ ≤ ρ ^ 2 → tsig W σ ≤ ρ' ^ 2

/-- What the class A identity along `ρ = 3/10` concludes: `t_σ(W) ≤ (3/10)²` implies
`t_σ(W) < 0.0598`. -/
def CapALastLadderConcl : Prop :=
  ∀ W σ, CaptureHyp W σ → tsig W σ ≤ (3 / 10) ^ 2 → tsig W σ < 598 / 10000

/-- What a class B certificate with the partner forms would conclude under the hypotheses of
`PropPartner`: it excludes `3/4 ≤ t_σ(W) ≤ 1`. -/
def PartnerRowConcl : Prop :=
  ∀ W σ, CaptureHyp W σ → (∀ m, pairDefect W σ m ≤ 13 / 100) →
    7 / 100 ≤ ∑ m, pairDefect W σ m → ∑ m, pairDefect W σ m ≤ 1 / 5 →
    ¬ (3 / 4 ≤ tsig W σ ∧ tsig W σ ≤ 1)

/-- The conclusions of the certificates that the proof of Proposition 5.3 uses. -/
structure CaptureConcl : Prop where
  /-- The first class B certificate excludes `[49/100, 1521/2500]`. -/
  b1 : CapBRowConcl (49 / 100) (1521 / 2500)
  /-- The second class B certificate excludes `[1521/2500, 289/400]`. -/
  b2 : CapBRowConcl (1521 / 2500) (289 / 400)
  /-- The third class B certificate excludes `[289/400, 3/4]`. -/
  b3 : CapBRowConcl (289 / 400) (3 / 4)
  /-- The 48 class A identities on cells exclude `[9/25, 49/100]`. -/
  cells : CapACellsConcl
  /-- `t ≤ (3/5)²` implies `t ≤ (9/20)²`. -/
  ladder1 : CapALadderConcl (3 / 5) (9 / 20)
  /-- `t ≤ (9/20)²` implies `t ≤ (3/10)²`. -/
  ladder2 : CapALadderConcl (9 / 20) (3 / 10)
  /-- `t ≤ (3/10)²` implies `t < 0.0598`. -/
  ladder3 : CapALastLadderConcl

end D4Packing.Capture
