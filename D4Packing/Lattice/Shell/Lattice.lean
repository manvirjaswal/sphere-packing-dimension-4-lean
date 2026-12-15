/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Lattice.D4

/-!
# The vectors of norm `2` of `√2D₄`

The points of `√2D₄` are the `√2 z` with `z ∈ ℤ⁴` of even coordinate sum. Those of norm `2`, the
set `R₀` of Section 7, are the `√2 z` with two coordinates of `z` equal to `±1` and two equal to
`0`; the next norm is at least `2√2`, and `R₀` generates `√2D₄`.
-/

namespace D4Packing.PackingBounds

open Real Finset

/-- The set `R₀` of the vectors of norm `2` of `√2D₄`. -/
def D4Shell : Set E4 := {x ∈ D4set | ‖x‖ = 2}

/-- The point `√2 z` of `ℝ⁴`, for `z ∈ ℤ⁴`. -/
noncomputable def D4scale (z : Fin 4 → ℤ) : E4 :=
  WithLp.toLp 2 (fun j => √2 * (z j : ℝ))

/-- `z ∈ ℤ⁴` is a root of `D₄`: two coordinates are `±1` and two are `0`. -/
def D4Root (z : Fin 4 → ℤ) : Prop :=
  (∀ j, z j = -1 ∨ z j = 0 ∨ z j = 1) ∧
    (univ.filter fun j => z j ≠ 0).card = 2

theorem D4_coordinates {x : E4} :
    x ∈ D4set ↔ ∃ z : Fin 4 → ℤ, (2 : ℤ) ∣ ∑ j, z j ∧ x = D4scale z := by
  simp only [D4set, Set.mem_ofPred_eq, Submodule.evenLattice, Submodule.mem_map,
    mem_evenLatticeInt]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, by ext j; simp [D4scale, WithLp.equiv, LinearMap.intCast]⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, by ext j; simp [D4scale, WithLp.equiv, LinearMap.intCast]⟩

theorem D4scale_norm_sq (z : Fin 4 → ℤ) :
    ‖D4scale z‖ ^ 2 = 2 * ((∑ j, z j ^ 2 : ℤ) : ℝ) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change ‖√2 * (z j : ℝ)‖ ^ 2 = _
  rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem D4_parity (z : Fin 4 → ℤ) :
    (2 : ℤ) ∣ ∑ j, z j ^ 2 ↔ (2 : ℤ) ∣ ∑ j, z j := by
  have hd : (2 : ℤ) ∣ (∑ j, z j ^ 2) - ∑ j, z j := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    obtain ⟨a, ha⟩ := Int.even_mul_pred_self (z i)
    exact ⟨a, by linear_combination ha⟩
  omega

theorem D4Root_iff (z : Fin 4 → ℤ) : D4Root z ↔ ∑ j, z j ^ 2 = 2 := by
  have hsum (h : ∀ j, z j = -1 ∨ z j = 0 ∨ z j = 1) :
      ∑ j, z j ^ 2 = ((univ.filter fun j => z j ≠ 0).card : ℤ) := by
    calc
      _ = ∑ j, if z j ≠ 0 then (1 : ℤ) else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        rcases h j with e | e | e <;> norm_num [e]
      _ = _ := by rw [← Finset.sum_filter]; simp
  constructor
  · rintro ⟨h, hc⟩
    rw [hsum h, hc]
    norm_num
  · intro he
    have h : ∀ j, z j = -1 ∨ z j = 0 ∨ z j = 1 := by
      intro j
      have hj : z j ^ 2 ≤ 2 :=
        (Finset.single_le_sum (f := fun k => z k ^ 2)
          (fun k _ => sq_nonneg _) (mem_univ j)).trans_eq he
      have hlo : -2 < z j := by nlinarith
      have hhi : z j < 2 := by nlinarith
      omega
    refine ⟨h, ?_⟩
    rw [hsum h] at he
    exact_mod_cast he

theorem D4_shell {x : E4} :
    x ∈ D4Shell ↔ ∃ z : Fin 4 → ℤ, D4Root z ∧ x = D4scale z := by
  constructor
  · rintro ⟨hx, hn⟩
    obtain ⟨z, _, rfl⟩ := D4_coordinates.mp hx
    refine ⟨z, (D4Root_iff z).mpr ?_, rfl⟩
    have e := D4scale_norm_sq z
    rw [hn] at e
    have : ((∑ j, z j ^ 2 : ℤ) : ℝ) = 2 := by linarith
    exact_mod_cast this
  · rintro ⟨z, hz, rfl⟩
    have he := (D4Root_iff z).mp hz
    refine ⟨D4_coordinates.mpr ⟨z, (D4_parity z).mp (by rw [he]), rfl⟩, ?_⟩
    have e := D4scale_norm_sq z
    rw [he] at e
    norm_num at e
    nlinarith [norm_nonneg (D4scale z)]

/-- `R₀` generates `√2D₄`, so that a frame `SR₀` generates the rotated copy `S√2D₄`, as in the
proof of Corollary 1.3. -/
theorem D4_shell_span : Submodule.span ℤ D4Shell = D4lat := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    rw [← D4set_eq]
    exact hx.1
  · change Submodule.span ℤ (Set.range d4basis) ≤ _
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    have hm : d4basis i ∈ D4set := by
      rw [D4set_eq]
      exact Submodule.subset_span (Set.mem_range_self i)
    refine ⟨hm, ?_⟩
    rw [d4basis_apply]
    have hs : ‖d4vec i‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
      fin_cases i <;> norm_num [Fin.sum_univ_four, d4vec_apply, d4row, Real.norm_eq_abs,
        sq_abs, Real.sq_sqrt]
    nlinarith [norm_nonneg (d4vec i)]

end D4Packing.PackingBounds
