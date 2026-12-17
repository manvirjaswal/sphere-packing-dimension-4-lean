/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Flags.Scalar.IntegralTest
import D4Packing.Flags.Scalar.BernsteinTensor
import D4Packing.Flags.Scalar.IntegralTestSound
import D4Packing.Flags.Scalar.Ineq25IntegralTest

/-!
# (2.5) from the finite check

`Ineq25Check` gives (2.5) (`ineq25_of_check`), hence all of (2.4)–(2.7) (`signs_of_check`). The
Bernstein coefficients computed by `convert` represent the cleared second integrand of Appendix A.3
(`convert_eval`), the integral test with subdivision is sound (`boxesC_sound`), and the
nonnegativity of the integrals, `VPos`, gives (2.5) (`ineq25_of_VPos`).
-/

namespace D4Packing.Scalar

open D4Packing.CellBounds Dep D4Packing.PackingBounds

/-- Every term `(m, x, p)` of the second integrand has `m ≤ N`, as `convert_eval` requires. -/
theorem termsB_deg (N : ℕ) : ∀ tm ∈ Dep.termsB N, tm.1 ≤ N := by
  intro tm h
  rw [termsB_eq, List.mem_append, List.mem_append, List.mem_flatMap] at h
  rcases h with (⟨j, hj, h⟩ | h) | h
  · rw [List.mem_range] at hj
    unfold perJ at h
    rw [List.mem_cons, List.mem_cons] at h
    rcases h with h | h | h
    · rw [h]; show j ≤ N; omega
    · rw [h]; show j ≤ N; omega
    · split at h
      · obtain ⟨kd, _, rfl⟩ := List.mem_map.mp h
        show j ≤ N; omega
      · simp at h
  · unfold epsT at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;> (rw [h]; exact Nat.zero_le _)
  · unfold CT at h
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
    exact Nat.zero_le _

/-- The integral test of Appendix A.5 for a list of terms: if it passes with its checks, then the
cleared polynomial has a nonnegative integral in `ω` for every continuous `η` with
`0 ≤ η(ω) ≤ 1 − ϑω²`. -/
theorem test_sound (N : ℕ) (t : List Term) (hj : ∀ tm ∈ t, tm.1 ≤ N) (hok : convertOK t N = true)
    (hb : (boxesC (2 * N + 2) (3 * N + 4) 13 (convert t N) 0 0 0 1 1).isSome = true)
    {ξ B : ℝ} (hx0 : 0 ≤ ξ) (hx1 : ξ ≤ 1) (hB0 : 0 ≤ B) (hB1 : B ≤ 1) {η : ℝ → ℝ} (hc :
        Continuous η)
    (hη : ∀ ω, 0 ≤ ω → ω ≤ 1 → 0 ≤ η ω ∧ η ω ≤ 1 - B * ξ / (2 + B + 2 * B * ξ) * ω ^ 2) :
    0 ≤ ∫ ω in (0 : ℝ)..1, (2 + B + B * ξ) ^ N * Edep t (η ω * (2 + B) / (2 + B + B * ξ)) ξ B := by
  obtain ⟨res, hres⟩ := Option.isSome_iff_exists.mp hb
  have h := boxesC_sound N (2 * N + 2) (3 * N + 4) 13 (convert t N) 0 0 0 1 1 res (length_convert t
      N) le_rfl le_rfl
    zero_le_one zero_le_one hres ξ B hx0 hx1 hB0 hB1 η hc (by
      intro ω h0 h1
      have := hη ω h0 h1
      simp only [Rat.cast_zero, Rat.cast_one, zero_add, mul_one]
      exact this)
  have hD : 2 + B + B * ξ ≠ 0 := by positivity
  simp_rw [convert_eval t N hok hj _ ξ B hD] at h
  exact h

theorem VPos_of_check (h : Ineq25Check) : VPos := by
  intro ξ B hx0 hx1 hB0 hB1 η hc hη
  unfold Ineq25Check ineq25Test at h
  rw [Bool.and_eq_true] at h
  exact test_sound 42 (Dep.termsB 42) (termsB_deg 42) h.1 h.2 hx0 hx1 hB0 hB1 hc hη

/-- **(2.5)**: the statement `Ineq25` holds, given `Ineq25Check`. -/
theorem ineq25_of_check (h : Ineq25Check) : Ineq25 := ineq25_of_VPos (VPos_of_check h)

/-- **(2.4)–(2.7)**: the statement `Ineqs24to27` holds, given `Ineq25Check`. -/
theorem signs_of_check (h : Ineq25Check) : Ineqs24to27 := ineqs24to27_of_ineq25 (ineq25_of_check h)

end D4Packing.Scalar
