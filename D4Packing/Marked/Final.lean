/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Marked.Marked
import D4Packing.Marked.Discount
import D4Packing.Marked.Chord

/-!
# Theorem 4.5 (b)

Theorem 4.5 (b) for a system that meets the conditions of Section 4.3 (`thm_marked`), with every
lemma its proof cites proved: Lemma 4.3 (`lem_global`), Lemma C.1 (`lem_discount_b`), Lemma 4.4
(`lem_root_a`, `lem_root_b`) and Lemma C.3 (`lem_poleterms`). The hypotheses on the certificate are
`MarkedConditions`; part (a), the identity (4.3) from the invariance under permutations, is not
derived: the identity is one of the hypotheses. `heavy_excluded` joins Lemma 4.2 and Theorem 4.5
(b).
-/

namespace D4Packing.Marked

open Finset D4Packing.PackingBounds
open scoped Classical

variable {C ι : Type} [Fintype C] [Fintype ι]

/-- Theorem 4.5 (b) with only the conditions on the data of (𝒮) that its proof uses:
`0 ≤ u_i ≤ ū_{r_i}` and `Σ u_i = 1` on `𝒰`. -/
theorem marked_exclusion (S : System C ι) (hS : S.MarksOK) (Υ : (ι → E4) → (ι → ℝ) → ℝ) (c : ℝ)
    (P : List (PairRow C)) (T : List (TripleRow C)) (hcheck : MarkedConditions S Υ c P T) :
    ¬ ∃ x u, S.Sol x u :=
  marked_exclusion_of lemDiscountB S hS Υ c P T hcheck

/-- **Theorem 4.5 (b).** Let `Υ` be a certificate for (𝒮), and let `Υ = C + Σ_τ 𝔼_τ R_τ` on unit
vectors and marks of sum `1`, with a constant `C` and rows `R_τ`. If `R_τ ≤ L_τ` on a set `𝒟_τ`
containing the cosines and marks of every pair or triple of type `τ` of every solution of (𝒮), and
`C + Σ_τ L_τ < 0`, then (𝒮) has no solution. (The hypotheses are `MarkedConditions`, which asks the
identity on the solutions of (𝒮) only; the system meets the conditions of Section 4.3,
`System.WellFormed`.) -/
theorem thm_marked (S : System C ι) (hS : S.WellFormed) (Υ : (ι → E4) → (ι → ℝ) → ℝ) (c : ℝ)
    (P : List (PairRow C)) (T : List (TripleRow C)) (hcheck : MarkedConditions S Υ c P T) :
    ¬ ∃ x u, S.Sol x u :=
  marked_exclusion S hS.marks Υ c P T hcheck

/-- Lemma 4.2 and Theorem 4.5 (b) together: for points and windows as in Lemma 4.2, a certificate
for the system with the caps (4.2) that meets the hypotheses of Theorem 4.5 (b) gives
`Σ_i K₁(s_i) < 24 − σ`. -/
theorem heavy_excluded (W : Windows C ι) (y : ι → E4)
    (hsep : ∀ i j, i ≠ j → 2 ≤ ‖y i - y j‖)
    (hwin : ∀ r, 2 ≤ W.a r ∧ W.a r ≤ W.v r ∧ W.v r ≤ 2.64)
    (hin : ∀ i, W.a (W.cls i) ≤ ‖y i‖ ∧ ‖y i‖ ≤ W.v (W.cls i))
    (hK : ∀ r, K1 (W.v r) < K1 (W.a r) ∨ W.a r = W.v r)
    (hσ : 0 ≤ W.σ) (hT : 0 < W.T)
    (hh : ∀ r, min 1 (W.A r) ≤ W.h r ∧ W.h r ≤ 1)
    (hsum : 1 ≤ ∑ r, (W.n r : ℝ) * W.h r)
    (Υ : (ι → E4) → (ι → ℝ) → ℝ) (c : ℝ) (P : List (PairRow C)) (T : List (TripleRow C))
    (hcheck : MarkedConditions W.system Υ c P T) : ∑ i, K1 ‖y i‖ < 24 - W.σ := by
  by_contra hcon
  obtain ⟨u, hu⟩ := heavy_solves W y hsep hwin hin hK hσ hT hh (not_lt.1 hcon) hsum
  exact marked_exclusion W.system (fun _ h => h) Υ c P T hcheck ⟨_, u, hu⟩

end D4Packing.Marked
