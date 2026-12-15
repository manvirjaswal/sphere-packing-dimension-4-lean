/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Capture.Defs

/-!
# A best rotation exists, and it is stationary

The capture certificates of Section D.6 start "after a best rotation": the minimum in `t_σ(W)` is
attained (`O(4)` is compact), and at a minimizer `Q` the displacements `e_r = Q⁻¹w_{σ⁻¹(r)} − u_r`
satisfy the six stationarity equations `Σ_r ⟨e_r, Ω u_r⟩ = 0` for the skew maps `Ω = Ω_kl`
(`Ω v = v_l e_k − v_k e_l`).

* `exists_best`: a minimizer exists, and its value is `t_σ(W)`.
* `stationary`: the six equations at a minimizer. The proof compares `Q` with `Q ∘ R_s`, `R_s` the
  rotation in the plane `(k,l)` by the rational point `((1−s²)/(1+s²), 2s/(1+s²))` of the circle; no
  calculus is used.
-/

open scoped RealInnerProductSpace
open Finset

namespace D4Packing.Capture

/-- The linear self-maps of `ℝ⁴` that preserve norms. -/
def isoSet : Set (E4 →L[ℝ] E4) := {f | ∀ x, ‖f x‖ = ‖x‖}

lemma isoSet_isClosed : IsClosed isoSet := by
  have h : isoSet = ⋂ x : E4, {f : E4 →L[ℝ] E4 | ‖f x‖ = ‖x‖} := by
    ext f; simp [isoSet]
  rw [h]
  exact isClosed_iInter fun x =>
    isClosed_eq ((ContinuousLinearMap.apply ℝ E4 x).continuous.norm) continuous_const

lemma isoSet_isBounded : Bornology.IsBounded isoSet := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, fun f hf => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact ContinuousLinearMap.opNorm_le_bound f zero_le_one (fun x => by rw [hf x, one_mul])

lemma isoSet_isCompact : IsCompact isoSet :=
  Metric.isCompact_of_isClosed_isBounded isoSet_isClosed isoSet_isBounded

/-- The error of a linear map, `Σ_i |w_i − f u_{σ(i)}|²`. -/
noncomputable def errL (W : Fin 24 → E4) (σ : Equiv.Perm (Fin 24)) (f : E4 →L[ℝ] E4) : ℝ :=
  ∑ i, ‖W i - f (root (σ i))‖ ^ 2

lemma errL_continuous (W : Fin 24 → E4) (σ : Equiv.Perm (Fin 24)) : Continuous (errL W σ) := by
  unfold errL
  refine continuous_finset_sum _ fun i _ => ?_
  exact ((continuous_const.sub
    (ContinuousLinearMap.apply ℝ E4 (root (σ i))).continuous).norm).pow 2

lemma errL_of_O4 (W : Fin 24 → E4) (σ : Equiv.Perm (Fin 24)) (Q : O4) :
    errL W σ (Q.toContinuousLinearEquiv : E4 →L[ℝ] E4) = errQ W σ Q := rfl

/-- A best rotation exists: some `Q ∈ O(4)` has `Σ|w_i − Q u_{σ(i)}|² ≤ Σ|w_i − Q' u_{σ(i)}|²` for
all `Q'`, and this value is `t_σ(W)`. -/
theorem exists_best (W : Fin 24 → E4) (σ : Equiv.Perm (Fin 24)) :
    ∃ Q : O4, (∀ Q' : O4, errQ W σ Q ≤ errQ W σ Q') ∧ errQ W σ Q = tsig W σ := by
  have hne : isoSet.Nonempty := ⟨ContinuousLinearMap.id ℝ E4, fun x => rfl⟩
  obtain ⟨f, hf, hmin⟩ := isoSet_isCompact.exists_isMinOn hne (errL_continuous W σ).continuousOn
  let li : E4 →ₗᵢ[ℝ] E4 := ⟨f.toLinearMap, hf⟩
  let Q : O4 := li.toLinearIsometryEquiv rfl
  have hQ : ∀ Q' : O4, errQ W σ Q ≤ errQ W σ Q' := by
    intro Q'
    have h1 : (Q'.toContinuousLinearEquiv : E4 →L[ℝ] E4) ∈ isoSet := fun x => Q'.norm_map x
    have h2 := hmin h1
    calc errQ W σ Q = errL W σ f := rfl
      _ ≤ errL W σ (Q'.toContinuousLinearEquiv : E4 →L[ℝ] E4) := h2
      _ = errQ W σ Q' := errL_of_O4 W σ Q'
  refine ⟨Q, hQ, le_antisymm ?_ (tsig_le W σ Q)⟩
  exact le_tsig W σ hQ

/-! ### Stationarity -/

/-- The skew map `Ω_kl`: `(Ω v)_k = v_l`, `(Ω v)_l = −v_k`, other coordinates 0. -/
noncomputable def Om (k l : Fin 4) (v : E4) : E4 :=
  WithLp.toLp 2 (fun m => if m = k then v l else if m = l then -v k else 0)

/-- The projection onto the plane `(k, l)`. -/
noncomputable def Pr (k l : Fin 4) (v : E4) : E4 :=
  WithLp.toLp 2 (fun m => if m = k then v k else if m = l then v l else 0)

/-- The rotation `R_s v = v + c'·P v + s'·Ω v` with `c' = −2s²/(1+s²)`, `s' = 2s/(1+s²)`. -/
noncomputable def Rot (k l : Fin 4) (s : ℝ) (v : E4) : E4 :=
  v + (-2 * s ^ 2 / (1 + s ^ 2)) • Pr k l v + (2 * s / (1 + s ^ 2)) • Om k l v

lemma Rot_add (k l : Fin 4) (s : ℝ) (v w : E4) : Rot k l s (v + w) = Rot k l s v + Rot k l s w := by
  ext m; simp only [Rot, Pr, Om, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
  split_ifs <;> ring

lemma Rot_smul (k l : Fin 4) (s c : ℝ) (v : E4) : Rot k l s (c • v) = c • Rot k l s v := by
  ext m; simp only [Rot, Pr, Om, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
  split_ifs <;> ring

lemma Rot_norm (k l : Fin 4) (hkl : k ≠ l) (s : ℝ) (v : E4) : ‖Rot k l s v‖ = ‖v‖ := by
  have hpos : 0 < 1 + s ^ 2 := by positivity
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  simp only [Rot, Pr, Om, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  fin_cases k <;> fin_cases l <;> simp at hkl ⊢ <;> field_simp <;> ring

/-- The rotation `R_s` as an element of `O(4)`. -/
noncomputable def RotO (k l : Fin 4) (hkl : k ≠ l) (s : ℝ) : O4 :=
  let L : E4 →ₗ[ℝ] E4 := ⟨⟨Rot k l s, Rot_add k l s⟩, Rot_smul k l s⟩
  let li : E4 →ₗᵢ[ℝ] E4 := ⟨L, Rot_norm k l hkl s⟩
  li.toLinearIsometryEquiv rfl

lemma RotO_apply (k l : Fin 4) (hkl : k ≠ l) (s : ℝ) (v : E4) :
    RotO k l hkl s v = Rot k l s v := rfl

lemma lin_zero_of_quad {a b : ℝ} (h : ∀ s : ℝ, -a * s ^ 2 + b * s ≤ 0) : b = 0 := by
  by_contra hb
  have h1 := h (b / (2 * (|a| + 1)))
  have hA : 0 < |a| + 1 := by positivity
  have hb2 : 0 < b ^ 2 := by positivity
  have key : -a * (b / (2 * (|a| + 1))) ^ 2 + b * (b / (2 * (|a| + 1))) =
      b ^ 2 / (2 * (|a| + 1)) * (1 - a / (2 * (|a| + 1))) := by field_simp; ring
  rw [key] at h1
  have h3 : a / (2 * (|a| + 1)) < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith [le_abs_self a]
  have : 0 < b ^ 2 / (2 * (|a| + 1)) * (1 - a / (2 * (|a| + 1))) :=
    mul_pos (div_pos hb2 (by positivity)) (by linarith)
  linarith

/-- The displacement of root `r` at the rotation `Q`: `e_r = Q⁻¹ w_{σ⁻¹(r)} − u_r`. -/
noncomputable def disp (W : Fin 24 → E4) (σ : Equiv.Perm (Fin 24)) (Q : O4) (r : Fin 24) : E4 :=
  Q.symm (W (σ.symm r)) - root r

lemma inner_Om_self (k l : Fin 4) (hkl : k ≠ l) (v : E4) : ⟪v, Om k l v⟫ = 0 := by
  simp only [Om, EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp]
  simp only [dotProduct, Fin.sum_univ_four, star_trivial]
  fin_cases k <;> fin_cases l <;> simp at hkl ⊢ <;> ring

/-- The six stationarity equations at a best rotation, `Σ_r ⟨e_r, Ω_kl u_r⟩ = 0`. -/
theorem stationary (W : Fin 24 → E4) (σ : Equiv.Perm (Fin 24)) (Q : O4)
    (hQ : ∀ Q' : O4, errQ W σ Q ≤ errQ W σ Q') (k l : Fin 4) (hkl : k ≠ l) :
    ∑ r, ⟪disp W σ Q r, Om k l (root r)⟫ = 0 := by
  -- compare `Q` with the rotations `Q ∘ R_s`
  set w' : Fin 24 → E4 := fun r => Q.symm (W (σ.symm r)) with hw'
  have herr : ∀ Q' : O4, errQ W σ Q' = ∑ r, ‖W (σ.symm r) - Q' (root r)‖ ^ 2 := by
    intro Q'; unfold errQ; rw [← σ.symm.sum_comp]; simp only [Equiv.apply_symm_apply]
  have hsplit : ∀ Q' : O4, errQ W σ Q' = ∑ r, ‖W (σ.symm r)‖ ^ 2 -
      2 * ∑ r, ⟪W (σ.symm r), Q' (root r)⟫ + ∑ r, ‖root r‖ ^ 2 := by
    intro Q'
    rw [herr]
    have e1 : ∀ r, ‖W (σ.symm r) - Q' (root r)‖ ^ 2 =
        ‖W (σ.symm r)‖ ^ 2 - 2 * ⟪W (σ.symm r), Q' (root r)⟫ + ‖root r‖ ^ 2 := by
      intro r; rw [norm_sub_sq_real, LinearIsometryEquiv.norm_map]
    simp only [e1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  have key : ∀ s : ℝ, ∑ r, ⟪w' r, Rot k l s (root r)⟫ ≤ ∑ r, ⟪w' r, root r⟫ := by
    intro s
    have h := hQ ((RotO k l hkl s).trans Q)
    rw [hsplit, hsplit] at h
    have e2 : ∀ r, ⟪W (σ.symm r), ((RotO k l hkl s).trans Q) (root r)⟫ =
        ⟪w' r, Rot k l s (root r)⟫ := by
      intro r
      rw [LinearIsometryEquiv.trans_apply, RotO_apply, hw']
      rw [← LinearIsometryEquiv.inner_map_map Q.symm, LinearIsometryEquiv.symm_apply_apply]
    have e3 : ∀ r, ⟪W (σ.symm r), Q (root r)⟫ = ⟪w' r, root r⟫ := by
      intro r
      rw [hw']
      rw [← LinearIsometryEquiv.inner_map_map Q.symm, LinearIsometryEquiv.symm_apply_apply]
    simp only [e2, e3] at h
    linarith
  -- the term of first order in `s` vanishes
  have hexp : ∀ s : ℝ, ∑ r, ⟪w' r, Rot k l s (root r)⟫ = ∑ r, ⟪w' r, root r⟫ +
      (-2 * s ^ 2 / (1 + s ^ 2)) * ∑ r, ⟪w' r, Pr k l (root r)⟫ +
      (2 * s / (1 + s ^ 2)) * ∑ r, ⟪w' r, Om k l (root r)⟫ := by
    intro s
    simp only [Rot, inner_add_right, inner_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hB : ∑ r, ⟪w' r, Om k l (root r)⟫ = 0 := by
    apply lin_zero_of_quad (a := ∑ r, ⟪w' r, Pr k l (root r)⟫)
    intro s
    have h1 := key s
    rw [hexp] at h1
    have hpos : 0 < 1 + s ^ 2 := by positivity
    set A := ∑ r, ⟪w' r, Pr k l (root r)⟫
    set B := ∑ r, ⟪w' r, Om k l (root r)⟫
    have h2 : (-2 * s ^ 2 / (1 + s ^ 2)) * A + (2 * s / (1 + s ^ 2)) * B ≤ 0 := by linarith
    have h3 : (-2 * s ^ 2 / (1 + s ^ 2)) * A + (2 * s / (1 + s ^ 2)) * B =
        (-2 * s ^ 2 * A + 2 * s * B) / (1 + s ^ 2) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    rw [h3, div_le_iff₀ hpos, zero_mul] at h2
    linarith
  unfold disp
  simp only [inner_sub_left, Finset.sum_sub_distrib, inner_Om_self k l hkl,
      Finset.sum_const_zero, sub_zero]
  exact hB

end D4Packing.Capture
