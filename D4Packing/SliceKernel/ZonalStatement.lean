/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.SliceKernel.Model
import D4Packing.SliceKernel.ZonalMatrixFacts

/-!
# The zonal identity, stated

The statement `ZonalAgrees p` that an evaluation rule `p` for the deposit's zonal polynomials gives
the frame kernel `Zfr` of the zonal matrices of level two. In the proof of Proposition 5.7
(Section D.6) the kernel polynomials are assembled from the blocks and the zonal polynomials of
[dLLdMK24, §3.3], for the Haar measure normalized to total mass `1`, and checked against this
definition in exact arithmetic; that check is this statement for the deposit's polynomials, proved
as `D4Packing.Zonal.zonalAgrees`.
-/

namespace D4Packing.SliceKernel

noncomputable section

/-- The zonal identity for an evaluation rule `p`.

The deposit holds the zonal polynomials as 490 blocks `ZONAL l1 l2 k1 k2`, one for each
`l1 ≥ l2 ≥ 0`, `l1 + l2 ≤ 14`, `k1 ≥ k2` in `{0, …, l1 − l2}` with `l2 + k1` and `l2 + k2` even; a
block is a polynomial `Σ c · s₁^{e₁} s₂^{e₂} s₃^{e₃} s₄^{e₄}`. Its evaluation rule
`p l1 l2 k1 k2 σ ν` is, with `m = l1 − l2`, `c₁(k) = l2 + m − k`, `c₂(k) = l2 + k`,
`Σ c · σ₀^{e₁} σ₁^{e₂} σ₂^{e₃} σ₃^{e₄} · ν₀^{(c₁(k1)−e₁−e₃)/2} ν₁^{(c₂(k1)−e₂−e₄)/2}
   ν₂^{(c₁(k2)−e₁−e₂)/2} ν₃^{(c₂(k2)−e₃−e₄)/2}`
(every exponent of a `ν` is a nonnegative integer). The identity says that for all pairs `(a, b)`,
`(a', b')` of orthogonal vectors of `ℝ⁴` (of any lengths, zero allowed) this equals the frame kernel
at `σ = (⟨a,a'⟩, ⟨b,a'⟩, ⟨a,b'⟩, ⟨b,b'⟩)`, `ν = (|a|², |b|², |a'|², |b'|²)`. For the pair `{x, y}`
of unit vectors the rule takes `a = x + y`, `b = x − y`.

It is an identity between polynomials in the 16 coordinates on the variety
`⟨a,b⟩ = ⟨a',b'⟩ = 0`. -/
def ZonalAgrees (p : ℕ → ℕ → ℕ → ℕ → (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ) : Prop :=
  ∀ l1 l2 k1 k2 : ℕ, l2 ≤ l1 → l1 + l2 ≤ 14 → k2 ≤ k1 → k1 ≤ l1 - l2 →
    Even (l2 + k1) → Even (l2 + k2) →
    ∀ a b a' b' : R4, dot a b = 0 → dot a' b' = 0 →
      p l1 l2 k1 k2 ![dot a a', dot b a', dot a b', dot b b']
          ![dot a a, dot b b, dot a' a', dot b' b']
        = Zfr l1 l2 k1 k2 a b a' b'

end

end D4Packing.SliceKernel
