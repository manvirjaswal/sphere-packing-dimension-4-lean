/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Bridge.Defs

/-!
# Nearly antipodal pairs

A nearly antipodal pair is a pair `{i, i'}` with `x_ii' < −c_*`, `c_* = 87/100` (Section 5.4). Two
unit vectors at cosine below `−87/100` to a third are at cosine above `2(87/100)² − 1 = 0.5138` to
each other, above the cap `318/625`; so for a `(4,24,318/625)` code no point lies in two nearly
antipodal pairs, and the nearly antipodal pairs form a matching. Also the number `m` of nearly
antipodal pairs and their total defect `Σ = Σ (1 + x_ii')`.
-/

namespace D4Packing.Bridge
open Finset
noncomputable section

/-- `{i, j}` is a nearly antipodal pair: `x_ij < −c_*`, `c_* = 87/100`. -/
def Strong (W : Fin 24 → E4) (i j : Fin 24) : Prop := inner ℝ (W i) (W j) < -(87 / 100 : ℝ)

theorem Strong.symm {W : Fin 24 → E4} {i j : Fin 24} (h : Strong W i j) : Strong W j i := by
  unfold Strong at *
  rw [real_inner_comm]; exact h

theorem Strong.ne {W : Fin 24 → E4} {i j : Fin 24} (hu : ∀ i, ‖W i‖ = 1)
    (h : Strong W i j) : i ≠ j := by
  rintro rfl
  unfold Strong at h
  rw [inner_self_of_unit (hu i)] at h
  norm_num at h

/-- Two unit vectors at cosine below `−87/100` to a third are at cosine above
`2(87/100)² − 1 = 0.5138` to each other (Section 5.4). -/
theorem inner_gt_of_two_strong {x y v : E4} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hv : ‖v‖ = 1)
    (h1 : inner ℝ x v < -(87 / 100 : ℝ)) (h2 : inner ℝ y v < -(87 / 100 : ℝ)) :
    (0.5138 : ℝ) < inner ℝ x y := by
  have hg := D4Packing.TwoClass.gram3 v x y hv hx hy
  rw [real_inner_comm x v, real_inner_comm y v] at hg
  set p := inner ℝ x v with hp
  set q := inner ℝ y v with hq
  set r := inner ℝ x y with hr
  have hp1 : -1 ≤ p := neg_one_le_inner hx hv
  have hq1 : -1 ≤ q := neg_one_le_inner hy hv
  by_contra hc
  push Not at hc
  have hp2 : 1 - p ^ 2 < 0.2431 := by nlinarith
  have hq2 : 1 - q ^ 2 < 0.2431 := by nlinarith
  have hp3 : 0 ≤ 1 - p ^ 2 := by nlinarith
  have hq3 : 0 ≤ 1 - q ^ 2 := by nlinarith
  have hpq : 0.7569 < p * q := by nlinarith
  have h3 : (1 - p ^ 2) * (1 - q ^ 2) < 0.2431 * 0.2431 := mul_lt_mul'' hp2 hq2 hp3 hq3
  have h4 : (0.2431 : ℝ) < p * q - r := by linarith
  have h5 : (0.2431 : ℝ) * 0.2431 < (p * q - r) ^ 2 := by nlinarith
  nlinarith

/-- The nearly antipodal pairs of a `(4,24,318/625)` code form a matching (Section 5.4): no point
lies in two nearly antipodal pairs. -/
theorem strong_unique {W : Fin 24 → E4} (hW : IsCode (318 / 625) W) {i j k : Fin 24}
    (h1 : Strong W i j) (h2 : Strong W i k) : j = k := by
  by_contra hjk
  have h := inner_gt_of_two_strong (hW.unit j) (hW.unit k) (hW.unit i) h1.symm h2.symm
  have hc := hW.cap j k hjk
  norm_num at h
  linarith

/-- The total defect `Σ`, the sum of the defects `ε_i = 1 + x_ii'` of the nearly antipodal pairs
(Section 5.4). -/
def SigmaW (W : Fin 24 → E4) : ℝ :=
  psum fun i j => if inner ℝ (W i) (W j) < -(87 / 100 : ℝ) then 1 + inner ℝ (W i) (W j) else 0

/-- The number `m` of nearly antipodal pairs. -/
def mStrong (W : Fin 24 → E4) : ℕ :=
  (Finset.univ.filter
      fun p : Fin 24 × Fin 24 => p.1 < p.2 ∧ inner ℝ (W p.1) (W p.2) < -(87 / 100 : ℝ)).card

end

end D4Packing.Bridge
