/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Capture.Pole
import D4Packing.Cases.Pairs.Hyps

/-!
# The certificate checks of Section 5

The checks behind Lemma 5.8: those of Proposition 5.3, of Proposition 5.5 with Lemma D.6, and of
Proposition 5.7, as hypotheses; and Lemma 5.8 from them, in the form Section 6 uses.
-/

namespace D4Packing.Hypotheses

open D4Packing.Capture D4Packing.Capture.Files

/-- The certificate checks of Section 5 and Appendix D. Each field states that data passing the
printed tests exist; the three slice fields are statements about the texts `data/slices/*.txt`,
which the Lean files read. -/
structure PoleChecks : Prop where
  /-- Proposition 5.3, the range `t_σ(W) ≤ 49/100` (Section D.6): the 48 cell rows and the three
  ladder rows have checked coefficient data. -/
  captureA : CapADataCheck
  /-- Proposition 5.3, the range `49/100 ≤ t_σ(W) ≤ 3/4` (Section D.6): the three certificates on
  `[49/100, 1521/2500]`, `[1521/2500, 289/400]` and `[289/400, 3/4]`. -/
  captureB : CapBDataCheck
  /-- Lemma D.6: the rounding-search certificate at `E₀ = 13/50` and cap `891/1024`, with 28
  classes. -/
  cover26 : D4Packing.Bridge.C26CoverCheck
  /-- Lemma D.6: the rounding-search certificate at `E₀ = 18/100`, with 4 classes. -/
  cover18 : D4Packing.Bridge.C18CoverCheck
  /-- Section D.2: (D.3) with the stored multipliers gives `𝓕 ≥ 1.5991602` (the paper prints `1.59`)
  for `m = 9`. -/
  tri9 : D4Packing.Bridge.TriM9Check
  /-- Section D.2: (D.3) with the stored multipliers gives `𝓕 ≥ 1.4082434` (the paper prints `1.40`)
  for `m = 10`. -/
  tri10 : D4Packing.Bridge.TriM10Check
  /-- Section D.2: (D.3) with the stored multipliers gives `𝓕 ≥ 1.0769207` (the paper prints `1.07`)
  for `m = 11`. -/
  tri11 : D4Packing.Bridge.TriM11Check
  /-- Section D.5: the 132 boxes for `Σ ≤ 3/10` give `𝓕 ≥ 1.1184144` (the paper prints `1.11`). -/
  boxes : D4Packing.Bridge.BoxesCheck
  /-- Section D.6, line tables: the ten pairs `(c, b)` that the boxes use, with the values `X` of
  the certificate package (which the paper does not print). -/
  lines : D4Packing.Bridge.LineRowsCheck
  /-- Section D.6, gaps by exclusion: the six gaps at `R² = 3/4`. -/
  exclusions : D4Packing.Bridge.ExclChecks
  /-- Proposition 5.7 for `φ = 17/5`: the certificate `lo.txt` passes its checks with `V_CERT ≤ 2`.
  -/
  lo : SliceFileCoeff fileProg fileCertLo (17 / 5) 2
  /-- Proposition 5.7 for `φ = 89/10`: the certificate `hi.txt` passes its checks with
  `V_CERT ≤ 25/2`. -/
  hi : SliceFileCoeff fileProg fileCertHi (89 / 10) (25 / 2)
  /-- Proposition 5.7 for `φ = 154/5`: the certificate `top.txt` passes its checks with
  `V_CERT ≤ 150`. -/
  top : SliceFileCoeff fileProg fileCertTop (154 / 5) 150

/-- Lemma 5.8 restricted to the configurations of Section 6 (24 inner points and one point of norm
in `[2.115246, 2.64]`). -/
theorem restrictPole (h : LemStabpole) : D4Packing.CasePairs.LemStabpoleRestricted := by
  intro y ys sep away bounds lower upper
  change ∀ i j, i ≠ j → 2 ≤ dist (y i) (y j) at sep
  change (9 / 500 : ℝ) < ∑ i, (‖y i‖ - 2)
  exact h y ys (fun i => (bounds i).1) ⟨lower, upper.trans (by norm_num)⟩ sep away

/-- Lemma 5.8, in the form of `restrictPole`, from the pole checks and the zonal identity. -/
theorem stabpole (p : PoleChecks) (z : D4Packing.SlicePolynomials.ZonalIdentity) :
    D4Packing.CasePairs.LemStabpoleRestricted :=
  restrictPole (lem_stabpole_from_checks p.captureA p.captureB p.cover26 p.cover18
    p.tri9 p.tri10 p.tri11 p.boxes p.lines p.exclusions z p.lo p.hi p.top)

end D4Packing.Hypotheses
