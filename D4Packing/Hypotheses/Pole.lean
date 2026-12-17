/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Capture.Pole
import D4Packing.Cases.Pairs.Hyps

/-!
# The certificate checks of Section 5

The checks behind Lemma 5.8: those of Proposition 5.3, of Proposition 5.5 with Lemma D.6, and of
Proposition 5.7, as hypotheses; and Lemma 5.8 from them, in the form Section 6 uses.
-/

namespace D4Packing.Hypotheses

open D4Packing.Capture D4Packing.Capture.Files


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
