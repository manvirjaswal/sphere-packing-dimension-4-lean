/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Bridge.Defs

/-!
# The minima in the squared error and the labeling distance are attained

The minimum over `O(4)` in `t_σ(W)` and the minimum over labelings in `d(W)` (Section 5.1) are
attained, so the infima `tsig` and `labDistSq` are the printed minima. The first follows from the
compactness of the set of linear isometries of `ℝ⁴`, the second from the finiteness of the set of
labelings.
-/

namespace D4Packing.Bridge
open Finset

/-- The error `Σ_i |w_i − f(u_σ(i))|²` of a labeling, with a continuous linear map `f` in place of
the orientation. -/
noncomputable def errL (W : Fin 24 → E4) (σ : Equiv.Perm (Fin 24)) (f : E4 →L[ℝ] E4) : ℝ :=
  ∑ i, ‖W i - f (root (σ i))‖ ^ 2

/-- The linear isometries of ℝ⁴ as a set of continuous linear maps. -/
def isoSet : Set (E4 →L[ℝ] E4) := {f | ∀ x, ‖f x‖ = ‖x‖}

theorem evc (x : E4) : Continuous fun f : E4 →L[ℝ] E4 => f x :=
  (ContinuousLinearMap.apply ℝ E4 x).continuous

theorem isoSet_closed : IsClosed isoSet := by
  have : isoSet = ⋂ x : E4, {f : E4 →L[ℝ] E4 | ‖f x‖ = ‖x‖} := by
    ext f; simp [isoSet]
  rw [this]
  refine isClosed_iInter fun x => ?_
  exact isClosed_eq (continuous_norm.comp (evc x)) continuous_const

theorem isoSet_bounded : Bornology.IsBounded isoSet := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨1, fun f hf => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound f zero_le_one fun x => ?_
  rw [hf x, one_mul]

theorem isoSet_compact : IsCompact isoSet :=
  Metric.isCompact_of_isClosed_isBounded isoSet_closed isoSet_bounded

theorem errL_continuous (W : Fin 24 → E4) (σ : Equiv.Perm (Fin 24)) : Continuous (errL W σ) := by
  unfold errL
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((continuous_const.sub (evc _)).norm).pow 2

/-- An element of `isoSet` as an element of `O(4)`. -/
noncomputable def toO4 (f : E4 →L[ℝ] E4) (hf : f ∈ isoSet) : O4 :=
  LinearIsometry.toLinearIsometryEquiv ⟨f.toLinearMap, hf⟩ rfl

theorem toO4_apply (f : E4 →L[ℝ] E4) (hf : f ∈ isoSet) (x : E4) : toO4 f hf x = f x := rfl

/-- The minimum over `O(4)` in the definition of `t_σ(W)` is attained. -/
theorem tsig_attained (W : Fin 24 → E4) (σ : Equiv.Perm (Fin 24)) :
    ∃ Q : O4, err W σ Q = tsig W σ := by
  have hne : isoSet.Nonempty := ⟨ContinuousLinearMap.id ℝ E4, fun x => rfl⟩
  obtain ⟨f, hf, hmin⟩ := isoSet_compact.exists_isMinOn hne (errL_continuous W σ).continuousOn
  refine ⟨toO4 f hf, le_antisymm ?_ (tsig_le_err W σ _)⟩
  refine le_ciInf fun Q => ?_
  have hQ : (Q.toContinuousLinearEquiv : E4 →L[ℝ] E4) ∈ isoSet := fun x => Q.norm_map x
  have h := hmin hQ
  simpa [errL, err, toO4_apply] using h

/-- The minimum over labelings in the definition of `d(W)` is attained. -/
theorem labDistSq_attained (W : Fin 24 → E4) : ∃ σ : Equiv.Perm (Fin 24), tsig W σ = labDistSq W :=
  exists_eq_ciInf_of_finite

theorem labDist_le_iff (W : Fin 24 → E4) {r : ℝ} (hr : 0 ≤ r) :
    labDist W ≤ r ↔ ∃ (σ : Equiv.Perm (Fin 24)) (Q : O4), err W σ Q ≤ r ^ 2 := by
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := labDistSq_attained W
    obtain ⟨Q, hQ⟩ := tsig_attained W σ
    refine ⟨σ, Q, ?_⟩
    rw [hQ, hσ]
    unfold labDist at h
    calc labDistSq W = Real.sqrt (labDistSq W) ^ 2 := (Real.sq_sqrt (labDistSq_nonneg W)).symm
      _ ≤ r ^ 2 := by
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  · rintro ⟨σ, Q, h⟩
    exact labDist_le_of_err hr h

end D4Packing.Bridge
