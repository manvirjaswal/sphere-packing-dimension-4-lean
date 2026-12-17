/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Engine.Positivity
import D4Packing.Engine.Radial.Radial
import D4Packing.Engine.Radial.Level
import D4Packing.Engine.Radial.Discount

/-!
# Propositions E.4 and E.5 with Lemma 4.1 (a) proved

`matZonalPSD` proves the statement `MatZonalPSD` of Lemma 4.1 (a) from `lem_positivity_a` of
`Engine/Positivity.lean`, and the namespace `Closed` states Propositions E.4 and E.5 without it as a
hypothesis.
-/

namespace D4Packing.Radial
open Finset Matrix D4Packing.PackingBounds

/-- Lemma 4.1 (a) in the form `MatZonalPSD`. -/
theorem matZonalPSD : MatZonalPSD := by
  intro m _ ι _ Q hQ x p k hk hx
  exact D4Packing.Engine.lem_positivity_a x hx Q hQ p k hk

namespace Closed

/-- **Proposition E.4**, as stated in `D4Packing.Radial.thm_radial`, with Lemma 4.1 (a) proved. -/
theorem thm_radial (C : RadClasses) {m : ℕ} (hC : C.ok) (R : RadCert m) (hR : R.psd)
    (φ : Fin C.n1 → ℝ)
    (hD0 : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, rowD C R K1 0 0 ξ ≤ 0)
    (hD1 : ∀ i : Fin C.n1, ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
        φ i ≤ C.hOf 1 ξ → rowD C R K1 1 (i.val + 1) ξ ≤ 0)
    (hP : ∀ (r l : Fin 2) (ξ ξ' x : ℝ), ξ ∈ Set.Icc (0 : ℝ) 1 → ξ' ∈ Set.Icc (0 : ℝ) 1 → -1 ≤ x →
      x ≤ kappaH (C.hOf r ξ) (C.hOf l ξ') → rowP R r l ξ ξ' x ≤ 0)
    (y : C.Pt → E4) (hy : Admissible C φ y) :
    ∑ a, K1 ‖y a‖ ≤ eV m ⬝ᵥ (R.M0 *ᵥ eV m) + ∑ a : C.Pt, R.bstar (rank a)
      + 2 * ((C.n0.choose 2 : ℝ) * R.eps00 + ((C.n0 : ℝ) * C.n1) * R.eps01
        + (C.n1.choose 2 : ℝ) * R.eps11) :=
  D4Packing.Radial.thm_radial C matZonalPSD hC R hR φ hD0 hD1 hP y hy

/-- **Proposition E.5**, as stated in `D4Packing.Radial.prop_level`, with Lemma 4.1 (a) proved. -/
theorem prop_level (C : RadClasses) {m : ℕ} (hC : C.ok) (R : RadCert m) (hR : R.psd)
    (φ : Fin C.n1 → ℝ) (Γ : ℝ → ℝ)
    (hΓc : ∀ r : Fin 2, ContinuousOn Γ (Set.Icc (2 * C.hlo r) (2 * C.hhi r)))
    (hΓK : ∀ r : Fin 2, ∀ s ∈ Set.Icc (2 * C.hlo r) (2 * C.hhi r), K1 s ≤ Γ s)
    (Ω : Fin 2 → ℝ → ℝ)
    (hD0 : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, rowDo C R Γ Ω 0 0 ξ ≤ 0)
    (hD1 : ∀ i : Fin C.n1, ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
        φ i ≤ C.hOf 1 ξ → rowDo C R Γ Ω 1 (i.val + 1) ξ ≤ 0)
    (hP : ∀ (r l : Fin 2) (ξ ξ' x : ℝ), ξ ∈ Set.Icc (0 : ℝ) 1 → ξ' ∈ Set.Icc (0 : ℝ) 1 → -1 ≤ x →
      x ≤ kappaH (C.hOf r ξ) (C.hOf l ξ') → rowPo C R Γ Ω r l ξ ξ' x ≤ 0)
    (htop : ∑ r : Fin 2, (C.n r : ℝ) * Γ (2 * C.hhi r) < 24)
    (hlev : eV m ⬝ᵥ (R.M0 *ᵥ eV m) + (C.n0 : ℝ) * R.bstar 0 + ∑ i ∈ Icc 1 C.n1, R.bstar i
      + 2 * ((C.n0.choose 2 : ℝ) * R.eps00 + ((C.n0 : ℝ) * C.n1) * R.eps01
        + (C.n1.choose 2 : ℝ) * R.eps11) < 24)
    (y : C.Pt → E4) (hy : Admissible C φ y) :
    ∑ a, K1 ‖y a‖ < 24 :=
  D4Packing.Radial.prop_level C matZonalPSD hC R hR φ Γ hΓc hΓK Ω hD0 hD1 hP htop hlev y hy

end Closed
end D4Packing.Radial
