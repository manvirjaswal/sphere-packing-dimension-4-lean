/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib
import D4Packing.Engine.Positivity

/-!
# Lemma 4.4: three-point forms

The index sets and vectors of the three-point forms of Section 4.3, and Lemma 4.4 (a) and (b)
(`lem_root_a`, `lem_root_b`) for any classes, degrees and matrices, from Lemma 4.1 (b). The mark
bounds `ū_r` of the paper are `h r` here, and the weights are `ω_0(i) = 1 − u_i/ū_r` (or `1` if
`ū_r = 0`) and `ω_1(i) = u_i`.
-/

namespace D4Packing.Engine
open Finset Matrix D4Packing.PackingBounds
open scoped Classical

variable {ι C : Type*} [Fintype ι] [Fintype C]

/-- The number of powers `1, x, …, x^{D−k}` (none if `D < k`). -/
def blen (D : ℤ) (k : ℕ) : ℕ := (D - k + 1).toNat

/-! ## Part (a) -/

/-- The index set of `F_{α,r,k}`: a first coordinate, for `k = 0` only, and for each class `s` a
block for the powers `x⁰, …, x^{D[r,s]−k}` (`D s` stands for `D_α[r,s]`, with `r` fixed). -/
abbrev IdxA (C : Type*) [Fintype C] (D : C → ℤ) (k : ℕ) : Type _ :=
  Fin (if k = 0 then 1 else 0) ⊕ (Σ s : C, Fin (blen (D s) k))

/-- The vector `e`: any value on the first coordinate (present for `k = 0` only), `0` elsewhere. -/
def eA {D : C → ℤ} {k : ℕ} (a : Fin (if k = 0 then 1 else 0) → ℝ) : IdxA C D k → ℝ := Sum.elim a 0

/-- The vector `q_j` of Lemma 4.4 (a) at the root `i`: `(1, x_ij, …, x_ij^{D[r, r_j]−k})` in the
block of the class of `j`. -/
noncomputable def qA (D : C → ℤ) (k : ℕ) (cls : ι → C) (x : ι → E4) (i j : ι) : IdxA C D k → ℝ
  | Sum.inl _ => 0
  | Sum.inr ⟨s, t⟩ => if cls j = s then (inner ℝ (x i) (x j)) ^ (t : ℕ) else 0

theorem eA_zero {D : C → ℤ} {k : ℕ} (a : Fin (if k = 0 then 1 else 0) → ℝ) (hk : k ≠ 0) :
    (eA (D := D) a) = 0 := by
  funext z
  rcases z with t | t
  · exact absurd t.2 (by simp [hk])
  · rfl

/-- The weights of Lemma 4.4 (a): `ω_0(i) = 1 − u_i/ū_r` (or `1` if `ū_r = 0`) and
`ω_1(i) = u_i`. -/
noncomputable def omega (h : C → ℝ) (r : C) (u : ι → ℝ) (α : Fin 2) (i : ι) : ℝ :=
  if α = 0 then (if h r = 0 then 1 else 1 - u i / h r) else u i

/-- **Lemma 4.4 (a).** Let `r` be a class, `k ≥ 0`, and `0 ≤ u_i ≤ ū_{r_i}`. Let `α ∈ {0, 1}`, with
`α = 1` only if `ū_r > 0`, and let the `Ψ_i` be formed as in Section 4.3 with integers `D_α[r, s]`
and a matrix `F = F_{α,r,k}`. Then `Σ_{r_i = r} ω_α(i) Ψ_i ≥ 0`. (Here `F` is positive semidefinite,
`ū` is `h`, and `Ψ_i` is `formB x i F (qA D k cls x i) k (eA a)`.) -/
theorem lem_root_a (cls : ι → C) (h : C → ℝ) (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ h (cls i))
    (x : ι → E4) (hx : ∀ i, ‖x i‖ = 1) (r : C) (k : ℕ) (α : Fin 2) (hα : α = 1 → 0 < h r)
        (D : C → ℤ)
    (F : Matrix (IdxA C D k) (IdxA C D k) ℝ) (hF : F.PosSemidef)
        (a : Fin (if k = 0 then 1 else 0) → ℝ) :
    0 ≤ ∑ i ∈ univ.filter (fun i => cls i = r),
      omega h r u α i * formB x i F (qA D k cls x i) k (eA a) := by
  have _ := hα
  refine Finset.sum_nonneg fun i hi => mul_nonneg ?_ ?_
  · have hr : cls i = r := (Finset.mem_filter.mp hi).2
    have hui := hu i
    rw [hr] at hui
    unfold omega
    split_ifs with h1 h2
    · exact zero_le_one
    · have hpos : 0 < h r := lt_of_le_of_ne (hui.1.trans hui.2) (Ne.symm h2)
      rw [sub_nonneg, div_le_one hpos]
      exact hui.2
    · exact hui.1
  · exact lem_positivity_b x hx i F hF _ k _ (fun hk => eA_zero a hk)

/-! ## Part (b) -/

/-- The index set of `F′`: as in (a), with `D′[r,s]` in place of `D_α[r,s]`, and a further block of
the same powers for the marked point of each class `s` with `ū_s > 0`. -/
abbrev IdxB (C : Type*) [Fintype C] (h : C → ℝ) (D : C → ℤ) (k : ℕ) : Type _ :=
  Fin (if k = 0 then 1 else 0) ⊕
      ((Σ s : C, Fin (blen (D s) k)) ⊕ (Σ s : {s : C // 0 < h s}, Fin (blen (D s.1) k)))

/-- The vector `e` of Lemma 4.4 (b): any value on the first coordinate (present for `k = 0` only),
`0` elsewhere. -/
def eB {h : C → ℝ} {D : C → ℤ} {k : ℕ} (a : Fin (if k = 0 then 1 else 0) → ℝ) : IdxB C h D k → ℝ :=
  Sum.elim a 0

/-- The vector `q_j` of Lemma 4.4 (b) at the root `i` and the marked point `M`: the powers of `x_ij`
in the block of the class of `j` and, if `j = M`, also in the further block of that class. -/
noncomputable def qB (h : C → ℝ) (D : C → ℤ) (k : ℕ) (cls : ι → C) (x : ι → E4) (i M j : ι) :
    IdxB C h D k → ℝ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl ⟨s, t⟩) => if cls j = s then (inner ℝ (x i) (x j)) ^ (t : ℕ) else 0
  | Sum.inr (Sum.inr ⟨s, t⟩) => if j = M ∧ cls j = s.1 then (inner ℝ (x i) (x j)) ^ (t : ℕ) else 0

theorem eB_zero {h : C → ℝ} {D : C → ℤ} {k : ℕ} (a : Fin (if k = 0 then 1 else 0) → ℝ)
    (hk : k ≠ 0) :
    (eB (h := h) (D := D) a) = 0 := by
  funext z
  rcases z with t | t
  · exact absurd t.2 (by simp [hk])
  · rfl

/-- **Lemma 4.4 (b).** Let `r` be a class, `k ≥ 0`, and `0 ≤ u_i ≤ ū_{r_i}`. Let the `Ψ^M_i` be
formed as in Section 4.3 with integers `D′[r, s]` and a matrix `F = F′` with the further blocks.
Then `Σ_{r_i = r} Σ_M u_M Ψ^M_i ≥ 0`. (Here `F′` is positive semidefinite, `M` runs over the points
of classes with `ū_s > 0`, and `Ψ^M_i` is `formB x i F (qB h D k cls x i M) k (eB a)`.) -/
theorem lem_root_b (cls : ι → C) (h : C → ℝ) (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ h (cls i))
    (x : ι → E4) (hx : ∀ i, ‖x i‖ = 1) (r : C) (k : ℕ) (D : C → ℤ)
    (F : Matrix (IdxB C h D k) (IdxB C h D k) ℝ) (hF : F.PosSemidef)
        (a : Fin (if k = 0 then 1 else 0) → ℝ) :
    0 ≤ ∑ i ∈ univ.filter (fun i => cls i = r), ∑ M ∈ univ.filter (fun M => 0 < h (cls M)),
      u M * formB x i F (qB h D k cls x i M) k (eB a) := by
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun M _ => mul_nonneg (hu M).1 ?_
  exact lem_positivity_b x hx i F hF _ k _ (fun hk => eB_zero a hk)

end D4Packing.Engine
