/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Rigidity.Labeling

/-!
# Lemma 5.9 and Proposition 5.2 as propositions

`LemContraction` is the statement of Lemma 5.9 for coordinate vectors with the dot product; it is
proved in `D4Packing.Rigidity.Contraction`. `ThmK5015` is the statement of Proposition 5.2. The
results of this folder that need Proposition 5.2 take it as a hypothesis; it is proved from its
certificates in `D4Packing.Capture.Coordinates`.
-/

open Matrix Finset Real

namespace D4Packing.Rigidity

/-- **Lemma 5.9.** Let `y_1, …, y_n` be distinct points of the unit sphere `S^{d−1}`, `d ≥ 3`,
write `ℓ(x, y) = arccos⟨x, y⟩`, and let `z_1, …, z_n ≥ 0` with `η = Σ_i z_i`. Then there are points
`y'_1, …, y'_n` of `S^{d−1}` with `ℓ(y'_i, y'_j) ≥ (ℓ(y_i, y_j) + z_i + z_j)/(1 + η/π)` for `i ≠ j`,
and `ℓ(y_i, y'_i) ≤ η`. (Points are coordinate vectors `Fin d → ℝ` with the dot product, and `η`
is written out as `Σ l, z l`.) -/
def LemContraction : Prop :=
  ∀ (d n : ℕ), 3 ≤ d → ∀ y : Fin n → Fin d → ℝ, (∀ i, y i ⬝ᵥ y i = 1) → Function.Injective y →
    ∀ z : Fin n → ℝ, (∀ i, 0 ≤ z i) →
      ∃ y' : Fin n → Fin d → ℝ, (∀ i, y' i ⬝ᵥ y' i = 1)
        ∧ (∀ i j, i ≠ j →
            (Real.arccos (y i ⬝ᵥ y j) + z i + z j) / (1 + (∑ l, z l) / π)
              ≤ Real.arccos (y' i ⬝ᵥ y' j))
        ∧ ∀ i, Real.arccos (y i ⬝ᵥ y' i) ≤ ∑ l, z l

/-- **Proposition 5.2.** Every `(4,24,1003/2000)` code has labeling distance at most `3/5`. (A
`(4,24,a)` code is a family `w` of 24 unit vectors of `ℝ⁴` with `w i ⬝ᵥ w j ≤ a` for `i ≠ j`; the
labeling distance is `labDist`.) -/
def ThmK5015 : Prop :=
  ∀ w : Fin 24 → Fin 4 → ℝ, (∀ i, w i ⬝ᵥ w i = 1) →
    (∀ i j, i ≠ j → w i ⬝ᵥ w j ≤ 1003 / 2000) → labDist w ≤ 3 / 5

end D4Packing.Rigidity
