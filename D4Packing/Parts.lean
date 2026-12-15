/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Hypotheses.Main
import D4Packing.Zonal.Identity
import D4Packing.Counts.ContactCriterion

/-!
# The parts of the main theorems

The zonal identity (proved in `D4Packing/Zonal/Identity.lean`), which the consequences of the
hypotheses take as an input; the volume inequality (1.2) for periodic packing sets, used by
Theorem 1.2; the four statements from which
Theorem 1.4 is proved; and the three parts of Theorem 1.4 (the bound, its attainment by `√2D₄`, and
the equality case in both directions), which `D4Packing/Main.lean` puts together.
-/

namespace D4Packing

open PackingBounds Real

/-- The zonal identity of the level-two step for all the nontrivial zonal blocks, proved in
`D4Packing/Zonal/Identity.lean`. -/
theorem zonal : SlicePolynomials.ZonalIdentity := Zonal.ZonalIdentity

/-- **(1.2) for periodic packing sets**, from the sign test of (2.5). -/
theorem volume (s : Scalar.Ineq25Check) : EqVolume := Scalar.volume_of_check s

/-- The four statements from which Theorem 1.4 and its equality case are proved: Proposition 3.5,
Proposition 3.7, Proposition 3.8 and Theorem 6.12. -/
theorem count_inputs (a : Hypotheses.CertificateChecks) (b : Radial.TammesValues) :
    PropNear ∧ PropMixed ∧ Prop33 ∧ ThmCases :=
  Hypotheses.inputs a.reduction a.pole a.cases b zonal

/-- **Theorem 1.4, the bound.** For `Y ⊂ ℝ⁴` with `|y| ≥ 2` for every `y ∈ Y` and `|y − y'| ≥ 2` for
all distinct `y, y' ∈ Y`, `Σ_{y∈Y} K₁(|y|) ≤ 24`; only finitely many terms are nonzero, so the sum
is a finite sum. -/
theorem count_bound (a : Hypotheses.CertificateChecks) (b : Radial.TammesValues) :
    ∀ Y : Set E4, (∀ y ∈ Y, 2 ≤ ‖y‖) → (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → 2 ≤ dist x y) →
      (Function.support (fun y : Y => K1 ‖(y : E4)‖)).Finite ∧ ∑' y : Y, K1 ‖(y : E4)‖ ≤ 24 := by
  obtain ⟨hn, hm, h33, hcases⟩ := count_inputs a b
  exact thm_count hn hm h33 hcases

/-- **Theorem 1.4, attainment.** Every nonzero vector of `√2D₄` has norm at least `2`; its vectors
of norm `2`, the shortest nonzero vectors, are `24` points at mutual distances at least `2`, and for
them `Σ K₁(|y|) = 24`.
-/
theorem count_attained :
    (∀ x ∈ D4set, x ≠ 0 → 2 ≤ ‖x‖) ∧ {x ∈ D4set | ‖x‖ = 2}.ncard = 24 ∧
      (∀ x ∈ {x ∈ D4set | ‖x‖ = 2}, ∀ y ∈ {x ∈ D4set | ‖x‖ = 2}, x ≠ y → 2 ≤ dist x y) ∧
      ∑' y : {x ∈ D4set | ‖x‖ = 2}, K1 ‖(y : E4)‖ = 24 := by
  have hmin : ∀ x ∈ D4set, x ≠ 0 → 2 ≤ ‖x‖ := by
    intro x hx hne
    rw [D4set_eq] at hx
    simpa using D4lat_sep x hx 0 (Submodule.zero_mem D4lat) hne
  have hlat : ∀ x ∈ {x ∈ D4set | ‖x‖ = 2}, x ∈ (D4lat : Set E4) := by
    intro x hx
    rw [← D4set_eq]
    exact hx.1
  refine ⟨hmin, D4_shell_card, fun x hx y hy hxy => D4lat_sep x (hlat x hx) y (hlat y hy) hxy, ?_⟩
  have hsame : {y ∈ {x ∈ D4set | ‖x‖ = 2} | ‖y‖ = 2} = {x ∈ D4set | ‖x‖ = 2} := by
    ext y
    exact ⟨fun h => h.1, fun h => ⟨h, h.2⟩⟩
  apply count_eq_24_of_contacts
  · rw [hsame]
    exact D4_shell_card
  · intro y hy hne
    exact absurd hy.2 hne

/-- **Theorem 1.4, the equality case, both ways.** Let `Y ⊂ ℝ⁴` be a set with `|y| ≥ 2` for every
`y ∈ Y` and `|y − y'| ≥ 2` for all distinct `y, y' ∈ Y`. Then `Σ_{y∈Y} K₁(|y|) = 24` if and only
if exactly `24` points of `Y` have norm `2` and no other point of `Y` has norm less than `ζ` (`→` is
the printed clause, `←` its converse). -/
theorem count_equality (a : Hypotheses.CertificateChecks) (b : Radial.TammesValues) :
    ∀ Y : Set E4, (∀ y ∈ Y, 2 ≤ ‖y‖) →
      (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → 2 ≤ dist x y) →
      ((∑' y : Y, K1 ‖(y : E4)‖) = 24 ↔
        {y ∈ Y | ‖y‖ = 2}.ncard = 24 ∧ ∀ y ∈ Y, ‖y‖ ≠ 2 → ζ ≤ ‖y‖) := by
  obtain ⟨hn, hm, h33, hcases⟩ := count_inputs a b
  intro Y hr hs
  exact ⟨fun h => count_ge_24_rigid hn hm h33 hcases Y hr hs h.ge,
    fun h => count_eq_24_of_contacts Y h.1 h.2⟩

end D4Packing
