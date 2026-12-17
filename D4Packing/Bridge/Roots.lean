/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Bridge.Defs

/-!
# The roots of D₄

Facts about the 24 roots `u_r` of `D₄` scaled to norm `1`, indexed as in `root2`: they are unit
vectors, their inner products are integers over `4`, and `u_r` and `u_s` are opposite exactly when
`s` is the index `negIdx r` of `−u_r`.
-/

namespace D4Packing.Bridge
open Finset

theorem inner_root (r s : Fin 24) :
    inner ℝ (root r) (root s) = ((∑ c, root2 r c * root2 s c : ℤ) : ℝ) / 4 := by
  simp only [root, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

theorem root2_self : ∀ r : Fin 24, ∑ c, root2 r c * root2 r c = 4 := by decide

theorem root2_opp : ∀ r s : Fin 24, (∑ c, root2 r c * root2 s c = -4) ↔ s = negIdx r := by decide

theorem root2_neg : ∀ (r : Fin 24) (c : Fin 4), root2 (negIdx r) c = - root2 r c := by decide

theorem negIdx_negIdx : ∀ r : Fin 24, negIdx (negIdx r) = r := by decide

theorem negIdx_ne : ∀ r : Fin 24, negIdx r ≠ r := by decide

theorem norm_root (r : Fin 24) : ‖root r‖ = 1 := by
  have h : inner ℝ (root r) (root r) = (1 : ℝ) := by
    rw [inner_root, root2_self]; norm_num
  rw [real_inner_self_eq_norm_sq] at h
  have h0 : 0 ≤ ‖root r‖ := norm_nonneg _
  nlinarith

theorem opposite_iff (r s : Fin 24) : Opposite r s ↔ s = negIdx r := by
  unfold Opposite
  rw [inner_root, ← root2_opp]
  constructor
  · intro h
    have h0 : ((∑ c, root2 r c * root2 s c : ℤ) : ℝ) = -4 := by linarith
    have h' : ((∑ c, root2 r c * root2 s c : ℤ) : ℝ) = ((-4 : ℤ) : ℝ) := by rw [h0]; norm_num
    exact_mod_cast h'
  · intro h
    rw [h]; norm_num

theorem root_negIdx (r : Fin 24) : root (negIdx r) = - root r := by
  ext c
  simp [root, root2_neg]
  ring

theorem Adjacent.ne {r s : Fin 24} (h : Adjacent r s) : r ≠ s := by
  rintro rfl
  unfold Adjacent at h
  rw [inner_root, root2_self] at h
  norm_num at h

end D4Packing.Bridge
