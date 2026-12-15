/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Rigidity.Near24
import D4Packing.Rigidity.Euclid
import D4Packing.Counts.Defs
import D4Packing.Basic.DensityStatement

/-!
# (4,24,1/2) codes, and frames

The last statement of Theorem 5.1: any 24 unit vectors of `ℝ⁴` with pairwise inner
products at most `1/2` are, in some order, an orthogonal image of `u_1, …, u_24`
(`cap_half_matrix`, `frame_of_cap_half`), with Propositions 5.2 and 5.3 as hypotheses. It is the
case `ε = 0` of the bound `27ε` (`D4Packing.Rigidity.thm_near24`). Then the frame statement of
Section 7: any 24 vectors of norm 2 in `ℝ⁴` at mutual distances at least 2 form a frame
(`frame_of_norm_two`). The set `R_0` of the 24 vectors of norm 2 of `√2 D₄` is
`{x ∈ D4set | ‖x‖ = 2}`.
-/

open Matrix Finset
open scoped RealInnerProductSpace

namespace D4Packing.ContactFrames

open D4Packing.Rigidity

/-- **Theorem 5.1**, last statement: any `24` unit vectors of `ℝ⁴` with pairwise inner
products at most `1/2` are, in some order, a rotated copy of `u_1, …, u_24`. (Here with an
orthogonal matrix `Q` in place of a rotation and `σ` for the order; Proposition 5.2 and
Proposition 5.3 are the hypotheses `hk` and `hc`.) -/
theorem cap_half_matrix (hk : ThmK5015) (hc : PropCapture) (w : Fin 24 → Fin 4 → ℝ)
    (hw : ∀ i, w i ⬝ᵥ w i = 1)
    (hx : ∀ i j, i ≠ j → w i ⬝ᵥ w j ≤ 1 / 2) :
    ∃ σ : Equiv.Perm (Fin 24), ∃ Q ∈ orthogonalGroup (Fin 4) ℝ,
      ∀ i, w i = Q *ᵥ u (σ i) := by
  obtain ⟨σ, Q, hQ, h⟩ := thm_near24_matrix (thm_near24 hk hc) 0 w le_rfl (by norm_num) hw
    (fun i j hij => (hx i j hij).trans (by norm_num))
  have hzero : labErr w σ Q = 0 := by
    refine le_antisymm (h.trans (by norm_num)) ?_
    unfold labErr
    exact Finset.sum_nonneg fun _ _ => dot_self_nonneg _
  refine ⟨σ, Q, hQ, fun i => ?_⟩
  unfold labErr at hzero
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => dot_self_nonneg _)).mp
    hzero i (Finset.mem_univ i)
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hi)

end D4Packing.ContactFrames

namespace D4Packing.PackingBounds

open D4Packing.ContactFrames D4Packing.Rigidity

/-- The last statement of Theorem 5.1 for points of `E4`: a linear isometry `S` of `ℝ⁴` and
an order `σ` with `W_i = S u_{σ(i)}`. -/
theorem frame_of_cap_half (hk : Rigidity.ThmK5015) (hc : Rigidity.PropCapture)
    (W : Fin 24 → E4) (hw : ∀ i, ‖W i‖ = 1)
    (hx : ∀ i j, i ≠ j → ⟪W i, W j⟫ ≤ 1 / 2) :
    ∃ S : E4 ≃ₗᵢ[ℝ] E4, ∃ σ : Equiv.Perm (Fin 24),
      ∀ i, W i = S (WithLp.toLp 2 (u (σ i))) := by
  obtain ⟨σ, Q, hQ, h⟩ := cap_half_matrix hk hc (fun i => (W i).ofLp)
    (fun i => (Rigidity.norm_one_iff _).mp (hw i))
    (fun i j hij => by rw [← Rigidity.inner_eq]; exact hx i j hij)
  -- the orthogonal matrix Q as a linear isometry of E4
  let L : E4 →ₗ[ℝ] E4 :=
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toLinearMap ∘ₗ Matrix.toLin' Q ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toLinearMap
  let li : E4 →ₗᵢ[ℝ] E4 := ⟨L, fun x => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Rigidity.norm_sq_eq,
      Rigidity.norm_sq_eq]
    exact orth_dot Q hQ x.ofLp x.ofLp⟩
  refine ⟨li.toLinearIsometryEquiv rfl, σ, fun i => ?_⟩
  exact congrArg (WithLp.toLp 2) (h i)

/-- The same with the order forgotten: the set of the `W_i` is an isometric image of the set of
the roots `u_i`. -/
theorem frame_range_of_cap_half (hk : Rigidity.ThmK5015) (hc : Rigidity.PropCapture)
    (W : Fin 24 → E4) (hw : ∀ i, ‖W i‖ = 1)
    (hx : ∀ i j, i ≠ j → ⟪W i, W j⟫ ≤ 1 / 2) :
    ∃ S : E4 ≃ₗᵢ[ℝ] E4, Set.range W = S '' Set.range (fun i => WithLp.toLp 2 (u i)) := by
  obtain ⟨S, σ, h⟩ := frame_of_cap_half hk hc W hw hx
  refine ⟨S, ?_⟩
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨σ i, rfl⟩, (h i).symm⟩
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨σ.symm j, by rw [h, Equiv.apply_symm_apply]⟩

/-- With an isometry `B` carrying `R_0` to the doubled roots `2u_i`, the doubled code `2W_i` is a
frame of Section 7: an isometric image of `R_0`. -/
theorem frame_shell_of_cap_half (hk : Rigidity.ThmK5015) (hc : Rigidity.PropCapture)
    (B : E4 ≃ₗᵢ[ℝ] E4)
    (hB : B '' {x ∈ D4set | ‖x‖ = 2} =
      Set.range (fun i => WithLp.toLp 2 (fun k => (U2 i k : ℝ))))
    (W : Fin 24 → E4) (hw : ∀ i, ‖W i‖ = 1)
    (hx : ∀ i j, i ≠ j → ⟪W i, W j⟫ ≤ 1 / 2) :
    ∃ S : E4 ≃ₗᵢ[ℝ] E4,
      Set.range (fun i => (2 : ℝ) • W i) = S '' {x ∈ D4set | ‖x‖ = 2} := by
  obtain ⟨S, h⟩ := frame_range_of_cap_half hk hc W hw hx
  have hu (i : Fin 24) : (2 : ℝ) • WithLp.toLp 2 (u i) =
      WithLp.toLp 2 (fun k => (U2 i k : ℝ)) := by
    ext k
    change 2 * ((U2 i k : ℝ) / 2) = (U2 i k : ℝ)
    ring
  have hSu (i : Fin 24) : (2 : ℝ) • S (WithLp.toLp 2 (u i)) =
      S (WithLp.toLp 2 (fun k => (U2 i k : ℝ))) := by
    rw [← hu, map_smul]
  refine ⟨B.trans S, ?_⟩
  have hcomp : (B.trans S) '' {x ∈ D4set | ‖x‖ = 2} =
      S '' (B '' {x ∈ D4set | ‖x‖ = 2}) := by rw [Set.image_image]; rfl
  rw [hcomp, hB]
  change Set.range ((fun x : E4 => (2 : ℝ) • x) ∘ W) = _
  rw [Set.range_comp, h, Set.image_image]
  ext x
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, (hSu i).symm⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, hSu i⟩

/-- Section 7, before the proof of Corollary 1.3: any `24` vectors of norm `2` in `ℝ⁴` at mutual
distances at least `2` form a frame. (A frame is `S R_0` with `S` orthogonal, here a linear
isometry; `B` is an isometry carrying `R_0` to the doubled roots.) -/
theorem frame_of_norm_two (hk : Rigidity.ThmK5015) (hc : Rigidity.PropCapture)
    (B : E4 ≃ₗᵢ[ℝ] E4)
    (hB : B '' {x ∈ D4set | ‖x‖ = 2} =
      Set.range (fun i => WithLp.toLp 2 (fun k => (U2 i k : ℝ))))
    (V : Fin 24 → E4) (hv : ∀ i, ‖V i‖ = 2)
    (hd : ∀ i j, i ≠ j → 2 ≤ dist (V i) (V j)) :
    ∃ S : E4 ≃ₗᵢ[ℝ] E4, Set.range V = S '' {x ∈ D4set | ‖x‖ = 2} := by
  let W := fun i => (1 / 2 : ℝ) • V i
  have hw (i) : ‖W i‖ = 1 := by
    rw [show W i = (1 / 2 : ℝ) • V i from rfl, norm_smul, hv, Real.norm_eq_abs]
    norm_num
  have hx (i j) (hij : i ≠ j) : ⟪W i, W j⟫ ≤ 1 / 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (hd i j hij) 2
    rw [dist_eq_norm, norm_sub_sq_real, hv, hv] at h
    simp only [W, real_inner_smul_left, real_inner_smul_right]
    linarith only [h]
  have he : (fun i => (2 : ℝ) • W i) = V := by
    funext i
    simp [W, smul_smul]
  simpa only [he] using frame_shell_of_cap_half hk hc B hB W hw hx


end D4Packing.PackingBounds
