/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Voronoi.OmegaFlag
import D4Packing.Voronoi.Cover

/-!
# The two apexes of four sites

Geometry for Lemma 2.3 with `k = 3`. The apex directions of four affinely independent sites are the
two unit normals `±e₀` of their hyperplane, so a set `Γ` of apex directions is `∅`, `{e₀}` or
`{e₀, −e₀}`, and `apexMeas Γ` is its number of elements (a unit segment has length `1`). The two
flags with apex directions `e₀` and `−e₀` lie on the two sides of the hyperplane, so their volumes
and fractions of directions add. The assembly with the one-flag formulas is `lem_flag_four`. Lemma
2.2 enters as the hypothesis `LemSites`.
-/

namespace D4Packing.Voronoi

open MeasureTheory Metric Set Real D4Packing.CellBounds D4Packing.PackingBounds

/-! ### Additivity across a hyperplane -/

/-- Two sets on the two closed sides of a hyperplane through `0` meet in a null set, so their
measures add. -/
theorem measure_union_halfspaces {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (μ : Measure F)
    [μ.IsAddHaarMeasure] {A B : Set F} (hB : MeasurableSet B) {n : F} (hn : n ≠ 0)
    (hA : ∀ w ∈ A, 0 ≤ inner ℝ w n) (hB' : ∀ w ∈ B, inner ℝ w n ≤ 0) :
    μ (A ∪ B) = μ A + μ B := by
  refine measure_union₀ hB.nullMeasurableSet ?_
  have hker : (LinearMap.ker (innerₛₗ ℝ n) : Submodule ℝ F) ≠ ⊤ := by
    intro htop
    have h : n ∈ LinearMap.ker (innerₛₗ ℝ n) := by rw [htop]; trivial
    rw [LinearMap.mem_ker] at h
    change inner ℝ n n = 0 at h
    exact hn (inner_self_eq_zero.1 h)
  refine measure_mono_null (fun w hw => ?_) (Measure.addHaar_submodule μ _ hker)
  have h1 := hA w hw.1
  have h2 := hB' w hw.2
  change w ∈ LinearMap.ker (innerₛₗ ℝ n)
  rw [LinearMap.mem_ker]
  change inner ℝ n w = 0
  rw [real_inner_comm]
  linarith

theorem measureReal_union_halfspaces {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (μ : Measure F)
    [μ.IsAddHaarMeasure] {A B : Set F} (hB : MeasurableSet B) {n : F} (hn : n ≠ 0)
    (hA : ∀ w ∈ A, 0 ≤ inner ℝ w n) (hB' : ∀ w ∈ B, inner ℝ w n ≤ 0) (hAf : μ A ≠ ⊤)
    (hBf : μ B ≠ ⊤) : μ.real (A ∪ B) = μ.real A + μ.real B := by
  rw [measureReal_def, measure_union_halfspaces μ hB hn hA hB', ENNReal.toReal_add hAf hBf]
  rfl

/-- The directions at `c` into a set that lies in a closed half-space bounded by a hyperplane
through `c` lie in the same half-space. -/
theorem dirCone_halfspace {K : Set E4} {c n : E4} (hK : ∀ y ∈ K, 0 ≤ inner ℝ (y - c) n) :
    ∀ w ∈ dirCone c K, 0 ≤ inner ℝ w n := by
  rintro w ⟨t, ht, hw⟩
  have h := hK _ hw
  rw [add_sub_cancel_left, real_inner_smul_left] at h
  exact (mul_nonneg_iff_of_pos_left ht).1 h

theorem convex_halfspace (c n : E4) : Convex ℝ {y : E4 | 0 ≤ inner ℝ (y - c) n} := by
  intro y hy z hz a b ha hb hab
  simp only [mem_setOf_eq] at hy hz ⊢
  have e : a • y + b • z - c = a • (y - c) + b • (z - c) + (a + b - 1) • c := by module
  rw [e, hab, sub_self, zero_smul, add_zero, inner_add_left, real_inner_smul_left,
    real_inner_smul_left]
  exact add_nonneg (mul_nonneg ha hy) (mul_nonneg hb hz)

variable {X : Set E4} {k : ℕ} {x : Fin (k + 1) → E4}

theorem isApexDir_neg {e : E4} (he : IsApexDir x e) : IsApexDir x (-e) :=
  ⟨by rw [norm_neg]; exact he.1, fun w hw => by rw [inner_neg_left, he.2 w hw, neg_zero]⟩

section Hyp

variable (hsites : LemSites) (hX : PackingSet X) (hc : Chain X x)
include hsites hX hc

/-- The flag with apex direction `e` lies on the side `e` of the hyperplane of the sites. -/
theorem flag_halfspace (hk : k < 4) {e : E4} (he : IsApexDir x e) :
    ∀ y ∈ flag x (apex x e), 0 ≤ inner ℝ (y - x 0) e := by
  have hq : ∀ i, i ≤ k → ∀ b, inner ℝ (qI x b i - x 0) e = 0 := by
    intro i hi b
    have h := qI_mem_affineSpan hsites hX hc (a := b) (i := i) (j := k) hi hi
    rw [pre_self] at h
    have hd := AffineSubspace.vsub_mem_direction h (subset_affineSpan ℝ _ ⟨0, rfl⟩)
    rw [real_inner_comm]
    exact he.2 _ hd
  have hapex : 0 ≤ inner ℝ (apex x e - x 0) e := by
    unfold apex
    rw [show qI x 0 k + √(2 - sI x k) • e - x 0 = (qI x 0 k - x 0) + √(2 - sI x k) • e by abel,
      inner_add_left, hq k le_rfl 0, real_inner_smul_left, real_inner_self_eq_norm_sq, he.1]
    simp only [one_pow, mul_one, zero_add]
    positivity
  have hqa : ∀ i, 0 ≤ inner ℝ (qI x (apex x e) i - x 0) e := by
    intro i
    by_cases hi : i ≤ k
    · rw [hq i hi]
    · have : qI x (apex x e) i = apex x e := by simp [qI, hi]
      rw [this]
      exact hapex
  refine convexHull_min ?_ (convex_halfspace (x 0) e)
  rintro y (rfl | rfl | rfl | rfl | rfl)
  · change 0 ≤ inner ℝ (x 0 - x 0) e
    rw [sub_self, inner_zero_left]
  · exact hqa 1
  · exact hqa 2
  · exact hqa 3
  · exact hqa 4

/-- For four sites the apex directions are `±e`. -/
theorem apexDir_eq_or_neg (hk : k = 3) {e e' : E4} (he : IsApexDir x e) (he' : IsApexDir x e') :
    e' = e ∨ e' = -e := by
  set D := (affineSpan ℝ (range x)).direction with hD
  have hD3 : Module.finrank ℝ D = 3 := by
    rw [hD, direction_affineSpan]
    exact (hc.affineIndependent hsites hX (by omega)).finrank_vectorSpan (by simp [hk])
  have h4 : Module.finrank ℝ E4 = 4 := by simp [E4]
  have hD1 : Module.finrank ℝ Dᗮ = 1 := by
    have := Submodule.finrank_add_finrank_orthogonal D
    omega
  have me : e ∈ Dᗮ := (Submodule.mem_orthogonal' D e).2 fun w hw => he.2 w hw
  have me' : e' ∈ Dᗮ := (Submodule.mem_orthogonal' D e').2 fun w hw => he'.2 w hw
  have hne : (⟨e, me⟩ : Dᗮ) ≠ 0 := by
    intro h
    have : e = 0 := congrArg Subtype.val h
    have h1 := he.1
    rw [this, norm_zero] at h1
    exact zero_ne_one h1
  obtain ⟨c, hcv⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 hD1 ⟨e', me'⟩
  have hce : c • e = e' := congrArg Subtype.val hcv
  have hn : |c| = 1 := by
    have := congrArg norm hce
    rw [norm_smul, he.1, he'.1, mul_one, Real.norm_eq_abs] at this
    exact this
  rcases abs_eq (zero_le_one) |>.1 hn with h | h
  · left; rw [← hce, h, one_smul]
  · right; rw [← hce, h, neg_one_smul]

end Hyp

/-! ### `apexMeas` for four sites -/

section Meas

variable {D : Submodule ℝ E4}

/-- The line `ℝ e₀` as a measure-preserving copy of `ℝ`, for a unit vector `e₀` of a line
`D^⊥`. -/
theorem exists_line_equiv (hD1 : Module.finrank ℝ Dᗮ = 1) {e0 : E4} (me : e0 ∈ Dᗮ)
    (h1 : ‖e0‖ = 1) : ∃ Φ : ℝ ≃ᵐ Dᗮ, MeasurePreserving Φ volume volume ∧
      ∀ t : ℝ, ((Φ t : Dᗮ) : E4) = t • e0 := by
  have hon : Orthonormal ℝ ![(⟨e0, me⟩ : Dᗮ)] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i; fin_cases j
    simp [Submodule.coe_inner, real_inner_self_eq_norm_sq, h1]
  let b : OrthonormalBasis (Fin 1) ℝ Dᗮ := OrthonormalBasis.mk hon (top_le_iff.2
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hD1])))
  refine ⟨(MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans
      ((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).trans b.measurableEquiv.symm), ?_, ?_⟩
  · exact (b.measurePreserving_measurableEquiv.symm.comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm).comp
      (volume_preserving_funUnique (Fin 1) ℝ).symm
  · intro t
    have e : ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans
        ((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).trans b.measurableEquiv.symm)) t =
        b.repr.symm (WithLp.toLp 2 fun _ => t) := rfl
    rw [e, ← b.sum_repr_symm, Fin.sum_univ_one]
    simp [b, OrthonormalBasis.coe_mk]

end Meas

end D4Packing.Voronoi
