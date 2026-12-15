/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Lattice.Shell.Lattice
import D4Packing.Rigidity.Roots

/-!
# The `24` vectors of norm `2` of `√2D₄`, numbered

The vectors of norm `2` of `√2D₄` are numbered by the roots `u₁, …, u₂₄` of Section 5.1: the
vector numbered `i` is `√2 zᵢ`, where `zᵢ` is `(a + b, a − b, c + d, c − d)/2` for
`2uᵢ = (a, b, c, d)`. Both directions of the numbering are checked in integer coordinates by
evaluation, so there are exactly `24` such vectors.
-/

namespace D4Packing.PackingBounds

open D4Packing.Rigidity

/-- The root `zᵢ = (a + b, a − b, c + d, c − d)/2` of `D₄`, for `2uᵢ = (a, b, c, d)`; the checks
below confirm that the divisions are exact. -/
def D4rowZ (i : Fin 24) : Fin 4 → ℤ :=
  ![(U2 i 0 + U2 i 1) / 2, (U2 i 0 - U2 i 1) / 2,
    (U2 i 2 + U2 i 3) / 2, (U2 i 2 - U2 i 3) / 2]

/-- The vector `√2 zᵢ` of norm `2` numbered `i`. -/
noncomputable def D4short (i : Fin 24) : E4 := D4scale (D4rowZ i)

/-- The coordinate `a − 1 ∈ {−1, 0, 1}` for `a ∈ {0, 1, 2}`. -/
private def digit (a : Fin 3) : ℤ := (a.val : ℤ) - 1

set_option maxHeartbeats 1600000 in
theorem D4_shell_range : D4Shell = Set.range D4short := by
  ext x
  rw [D4_shell]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hb (j : Fin 4) : ∃ a : Fin 3, z j = digit a := by
      rcases hz.1 j with e | e | e
      · exact ⟨0, e⟩
      · exact ⟨1, e⟩
      · exact ⟨2, e⟩
    obtain ⟨a, ea⟩ := hb 0
    obtain ⟨b, eb⟩ := hb 1
    obtain ⟨c, ec⟩ := hb 2
    obtain ⟨d, ed⟩ := hb 3
    have he := (D4Root_iff z).mp hz
    rw [Fin.sum_univ_four, ea, eb, ec, ed] at he
    have cover : ∀ a b c d : Fin 3,
        digit a ^ 2 + digit b ^ 2 + digit c ^ 2 + digit d ^ 2 = 2 →
        ∃ i : Fin 24, D4rowZ i 0 = digit a ∧ D4rowZ i 1 = digit b ∧
          D4rowZ i 2 = digit c ∧ D4rowZ i 3 = digit d := by decide +kernel
    obtain ⟨i, h0, h1, h2, h3⟩ := cover a b c d he
    refine ⟨i, congrArg D4scale ?_⟩
    funext j
    fin_cases j
    · exact h0.trans ea.symm
    · exact h1.trans eb.symm
    · exact h2.trans ec.symm
    · exact h3.trans ed.symm
  · rintro ⟨i, rfl⟩
    refine ⟨D4rowZ i, (D4Root_iff _).mpr ?_, rfl⟩
    rw [Fin.sum_univ_four]
    exact (show ∀ i : Fin 24, D4rowZ i 0 ^ 2 + D4rowZ i 1 ^ 2 +
      D4rowZ i 2 ^ 2 + D4rowZ i 3 ^ 2 = 2 by decide +kernel) i

theorem D4short_injective : Function.Injective D4short := by
  intro i j h
  have inj : ∀ i j : Fin 24, (∀ k : Fin 4, D4rowZ i k = D4rowZ j k) → i = j := by
    decide +kernel
  apply inj
  intro k
  have e := congrArg (fun v : E4 => v k) h
  change Real.sqrt 2 * (D4rowZ i k : ℝ) = Real.sqrt 2 * (D4rowZ j k : ℝ) at e
  have e' := mul_left_cancel₀ (by positivity : Real.sqrt 2 ≠ 0) e
  exact_mod_cast e'

theorem D4_shell_card : D4Shell.ncard = 24 := by
  rw [D4_shell_range, Set.ncard_range_of_injective D4short_injective]
  simp

end D4Packing.PackingBounds
