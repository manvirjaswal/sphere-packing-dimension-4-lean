/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.SliceKernel.Certificates.Zonal

/-!
# The zonal identity for the nontrivial blocks

`ZonalIdentity` is the zonal identity `ZonalAgrees pFile` for every block other than `(0,0,0,0)`;
with the block `(0,0,0,0)`, proved in `Zonal`, it gives the identity for all 490 blocks
(`zonalAgrees_of_zonalIdentity`). It is proved as `D4Packing.Zonal.ZonalIdentity`.
-/

namespace D4Packing.SlicePolynomials
open D4Packing.SliceKernel

/-- The zonal identity for the deposit's polynomials at every block other than `(0,0,0,0)`. -/
def ZonalIdentity : Prop :=
  ∀ l1 l2 k1 k2 : ℕ, l2 ≤ l1 → l1 + l2 ≤ 14 → k2 ≤ k1 → k1 ≤ l1 - l2 →
    Even (l2 + k1) → Even (l2 + k2) → (l1, l2, k1, k2) ≠ (0, 0, 0, 0) →
    ∀ a b a' b' : R4, dot a b = 0 → dot a' b' = 0 →
      pFile l1 l2 k1 k2 ![dot a a', dot b a', dot a b', dot b b']
          ![dot a a, dot b b, dot a' a', dot b' b']
        = Zfr l1 l2 k1 k2 a b a' b'

theorem zonalAgrees_of_zonalIdentity (h : ZonalIdentity) : ZonalAgrees pFile := by
  intro l1 l2 k1 k2 h1 h2 h3 h4 h5 h6 a b a' b' hab hab'
  by_cases h0 : (l1, l2, k1, k2) = (0, 0, 0, 0)
  · simp only [Prod.mk.injEq] at h0
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h0
    exact zonal_identity_0000 a b a' b'
  · exact h l1 l2 k1 k2 h1 h2 h3 h4 h5 h6 h0 a b a' b' hab hab'

end D4Packing.SlicePolynomials
