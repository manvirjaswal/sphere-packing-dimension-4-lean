/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Counts.Defs

/-!
# The system (𝒮) and Lemma C.3

The data of the system (𝒮) of Section 4.3 (`SysS`) and its solutions (`SysS.Sol`), and Lemma C.3: a
count `c (J̄ − Σ_i J(x_{i*}, u_i))` is nonnegative on every solution (`lem_poleterms`). The mark
bounds `ū_r` of the paper are `h r` here.
-/

namespace D4Packing.Engine
open Finset D4Packing.PackingBounds


/-- A solution of (𝒮): unit vectors `x_i` of `ℝ⁴` and `u ∈ 𝒰` with `x_ij ≤ β_{r_i r_j}(u_i, u_j)`
for `i ≠ j`. -/
def SysS.Sol {ι C : Type*} (S : SysS ι C) (x : ι → E4) (u : ι → ℝ) : Prop :=
  (∀ i, ‖x i‖ = 1) ∧ u ∈ S.U ∧ ∀ i j,
      i ≠ j → inner ℝ (x i) (x j) ≤ S.β (S.cls i) (S.cls j) (u i) (u j)


/-- **Lemma C.3.** Let `*` be a point, the pole, and `s` a class; let `J̄` be a number and `J` a
function such that `Σ_i J(x_{i*}, u_i) ≤ J̄` on every solution of (𝒮), the sum running over the
points `i` of class `s`; and let `c ≥ 0`, or let `c` be an affine function of `u_*` that is
nonnegative on `𝒰`. Then the count `c (J̄ − Σ_i J(x_{i*}, u_i))` is nonnegative on every solution of
(𝒮). -/
theorem lem_poleterms {ι C : Type*} [Fintype ι] [DecidableEq C] (S : SysS ι C) (pole : ι) (s : C)
    (Jbar : ℝ)
    (J : ℝ → ℝ → ℝ)
    (hJ : ∀ x u, S.Sol x u →
      ∑ i ∈ univ.filter (fun i => S.cls i = s), J (inner ℝ (x i) (x pole)) (u i) ≤ Jbar)
    (c : ℝ → ℝ) (hc : CountCoef S pole c) :
    ∀ x u, S.Sol x u →
      0 ≤ c (u pole) * (Jbar - ∑ i ∈ univ.filter (fun i => S.cls i = s),
          J (inner ℝ (x i) (x pole)) (u i)) := by
  intro x u hsol
  apply mul_nonneg _ (sub_nonneg.mpr (hJ x u hsol))
  rcases hc with ⟨c₀, h0, hc⟩ | ⟨a, b, hc, hab⟩
  · rw [hc]; exact h0
  · rw [hc]; exact hab u hsol.2.1

end D4Packing.Engine
