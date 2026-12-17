/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs

/-!
# Codes, labelings and the energy `𝓕` of Section 5.1

The objects of Section 5.1: the 24 roots `u_1, …, u_24` of `D₄` scaled to norm `1` (`root`),
adjacent and opposite roots, a `(4,24,a)` code (`IsCode`), the squared error `t_σ(W)` of a labeling
`σ` (`tsig`), the labeling distance `d(W)` (`labDist`), the polynomial `𝓗` (`hpoly`) and the energy
`𝓕(W) = Σ_{i<j} 𝓗(x_ij)` (`Fen`). The roots are indexed so that `±e_k` sit at `2k, 2k+1` and the
sixteen vectors `(±½, ±½, ±½, ±½)` at `8 + 2m` (first coordinate `+½`, the signs of the others given
by the bits of `m`) and `8 + 2m + 1` (its negative); so the 12 opposite pairs are `{2m, 2m+1}`. The
minimum over `O(4)` in `t_σ(W)` is written as an infimum over the linear isometries of `ℝ⁴`, and the
minimum over labelings as an infimum over the permutations; both are attained.
-/

open scoped RealInnerProductSpace
open Finset

namespace D4Packing.Capture

/-- Euclidean 4-space ℝ⁴. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The coordinates of the 24 roots of `D₄` scaled to norm `1`, in the order of the module
docstring. -/
noncomputable def rootCoord (r : Fin 24) (k : Fin 4) : ℝ :=
  if r.val < 8 then
    (if k.val = r.val / 2 then (if r.val % 2 = 0 then 1 else -1) else 0)
  else
    (if (r.val - 8) % 2 = 0 then (1 : ℝ) else -1) * (1 / 2) *
      (if k.val = 0 then 1 else if Nat.testBit ((r.val - 8) / 2) (k.val - 1) then -1 else 1)

/-- The root `u_r` of D₄, as a vector of ℝ⁴. -/
noncomputable def root (r : Fin 24) : E4 := WithLp.toLp 2 (rootCoord r)

/-- Two roots are adjacent if their inner product is `1/2` (the 96 edges of the 24-cell). -/
def Adjacent (r s : Fin 24) : Prop := ⟪root r, root s⟫ = 1 / 2

/-- The two roots of the `m`-th opposite pair, `2m` and `2m+1`. -/
def oppA (m : Fin 12) : Fin 24 := ⟨2 * m.val, by omega⟩
/-- The second root `2m + 1` of the `m`-th opposite pair, the negative of `oppA m`. -/
def oppB (m : Fin 12) : Fin 24 := ⟨2 * m.val + 1, by omega⟩

/-- A `(4,24,a)` code: 24 unit vectors of ℝ⁴ with `⟨w_i, w_j⟩ ≤ a` for `i ≠ j`. -/
def IsCode (a : ℝ) (W : Fin 24 → E4) : Prop :=
  (∀ i, ‖W i‖ = 1) ∧ ∀ i j, i ≠ j → ⟪W i, W j⟫ ≤ a

/-- O(4), the linear isometries of ℝ⁴. -/
abbrev O4 := E4 ≃ₗᵢ[ℝ] E4

/-- The sum `Σ_i |w_i − Q u_{σ(i)}|²` for one `Q`. -/
noncomputable def errQ (W : Fin 24 → E4) (σ : Equiv.Perm (Fin 24)) (Q : O4) : ℝ :=
  ∑ i, ‖W i - Q (root (σ i))‖ ^ 2

/-- The squared error `t_σ(W) = min_{Q ∈ O(4)} Σ_i |w_i − Q u_{σ(i)}|²` of the labeling `σ`. -/
noncomputable def tsig (W : Fin 24 → E4) (σ : Equiv.Perm (Fin 24)) : ℝ :=
  ⨅ Q : O4, errQ W σ Q

/-- The labeling distance `d(W) = min_σ t_σ(W)^{1/2}`. -/
noncomputable def labDist (W : Fin 24 → E4) : ℝ :=
  ⨅ σ : Equiv.Perm (Fin 24), Real.sqrt (tsig W σ)

/-- `𝓗(t) = (4096/81) [(t+1)(t+½) t (t−½)]²`, which vanishes exactly at the inner products
`−1, −½, 0, ½` of the roots. -/
noncomputable def hpoly (t : ℝ) : ℝ :=
  4096 / 81 * ((t + 1) * (t + 1 / 2) * t * (t - 1 / 2)) ^ 2

/-- The energy `𝓕(W) = Σ_{i<j} 𝓗(x_ij)`, `x_ij = ⟨w_i, w_j⟩`. -/
noncomputable def Fen (W : Fin 24 → E4) : ℝ :=
  ∑ i, ∑ j, if i < j then hpoly ⟪W i, W j⟫ else 0

/-! ### Basic facts -/

lemma errQ_nonneg (W : Fin 24 → E4) (σ : Equiv.Perm (Fin 24)) (Q : O4) : 0 ≤ errQ W σ Q :=
  Finset.sum_nonneg (fun _ _ => by positivity)

lemma tsig_bddBelow (W : Fin 24 → E4) (σ : Equiv.Perm (Fin 24)) :
    BddBelow (Set.range (errQ W σ)) :=
  ⟨0, by rintro _ ⟨Q, rfl⟩; exact errQ_nonneg W σ Q⟩

lemma tsig_le (W : Fin 24 → E4) (σ : Equiv.Perm (Fin 24)) (Q : O4) : tsig W σ ≤ errQ W σ Q :=
  ciInf_le (tsig_bddBelow W σ) Q

lemma le_tsig (W : Fin 24 → E4) (σ : Equiv.Perm (Fin 24)) {c : ℝ} (h : ∀ Q : O4, c ≤ errQ W σ Q) :
    c ≤ tsig W σ :=
  le_ciInf h

lemma root_oppB (m : Fin 12) : root (oppB m) = - root (oppA m) := by
  ext k
  simp only [root, oppA, oppB, PiLp.neg_apply, WithLp.ofLp_toLp, rootCoord]
  fin_cases m <;> fin_cases k <;> norm_num [Nat.testBit]

end D4Packing.Capture
