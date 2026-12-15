/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.PeriodicEquality.Deficit

/-!
# Theorem 1.2

The proof of Theorem 1.2 in Section 7: in a periodic packing of density `π²/16` every center has
weighted count `24` (`period_deficit`), so by the equality case of Theorem 1.4 every ball touches
exactly `24` others, and Corollary 1.3 applies. The equality case and Corollary 1.3 enter as the
statements `CountEquality` and `CorContacts`.
-/

namespace D4Packing.PeriodicEquality
open D4Packing.PackingBounds Real

/-- The equality case of Theorem 1.4 as the proof of Theorem 1.2 uses it: a center of a packing set
with weighted count `24` touches exactly `24` others. -/
def CountEquality : Prop :=
  ∀ {X : Set E4}, (∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2 ≤ dist x y) →
    ∀ {p : E4}, p ∈ X → Wcount X p = 24 → {y ∈ X | dist p y = 2}.ncard = 24

/-- **Corollary 1.3.** A nonempty packing of unit balls in `ℝ⁴` in which every ball touches exactly
`24` others is a translate of `S√2D₄` for some rotation `S` of `ℝ⁴`. (Here the rotation is `T` and
the translation is by `C`.) -/
def CorContacts : Prop :=
  ∀ X : Set E4, X.Nonempty → (∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2 ≤ dist x y) →
    (∀ p ∈ X, {y ∈ X | dist p y = 2}.ncard = 24) →
    ∃ (C : E4) (T : E4 ≃ₗᵢ[ℝ] E4), LinearMap.det T.toLinearEquiv.toLinearMap = 1 ∧
      X = (fun v => C + T v) '' D4set

/-- Theorem 1.2 from the weighted count `24` at every center, the equality case of Theorem 1.4 and
Corollary 1.3. (Any lattice of periods of the packing will do.) -/
theorem thm_unique
    (hfull : ∀ S : PeriodicSpherePacking 4, S.separation = 2 →
      S.density = ENNReal.ofReal (π ^ 2 / 16) → ∀ x ∈ S.centers, Wcount S.centers x = 24)
    (heq : CountEquality) (hcontacts : CorContacts)
    (S : PeriodicSpherePacking 4) (h₂ : S.separation = 2)
    (hd : S.density = ENNReal.ofReal (π ^ 2 / 16)) :
    ∃ (C : E4) (T : E4 ≃ₗᵢ[ℝ] E4), LinearMap.det T.toLinearEquiv.toLinearMap = 1 ∧
      S.centers = (fun v => C + T v) '' D4set := by
  have hs := packing_sep S.toSpherePacking h₂
  apply hcontacts S.centers (periodic_nonempty S h₂ hd) hs
  intro x hx
  exact heq hs hx (hfull S h₂ hd x hx)

/-- Theorem 1.2 from (1.2), Theorem 1.4 with its equality case, and Corollary 1.3. -/
theorem thm_unique_of_volume_count (hV : EqVolume) (hC : ThmCount)
    (heq : CountEquality) (hcontacts : CorContacts)
    (S : PeriodicSpherePacking 4) (h₂ : S.separation = 2)
    (hd : S.density = ENNReal.ofReal (π ^ 2 / 16)) :
    ∃ (C : E4) (T : E4 ≃ₗᵢ[ℝ] E4), LinearMap.det T.toLinearEquiv.toLinearMap = 1 ∧
      S.centers = (fun v => C + T v) '' D4set :=
  thm_unique (period_deficit hV hC) heq hcontacts S h₂ hd

end D4Packing.PeriodicEquality
