/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Voronoi.SitesInt
import D4Packing.Voronoi.FlagFourSites
import D4Packing.Voronoi.ThetaFlag
import D4Packing.Voronoi.OmegaFlag

/-!
# Lemma 2.3 for orders of two sites

The case `k = 1` of Lemma 2.3 as stated in `StatedOnly.LemFlag`, from Lemma 2.2 (`LemSites`): the
volume and the two fractions of directions of the flags of an order of two sites, as densities with
respect to area on the unit 2-sphere of apex directions.
-/

namespace D4Packing.Voronoi

open MeasureTheory Metric Set Real D4Packing.CellBounds D4Packing.PackingBounds

noncomputable section

theorem Etri_const (c : ℝ) : (Etri fun _ _ => c) = c := by
  unfold Etri
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_mul_const,
    integral_id]
  ring

variable {X : Set E4} {k : ℕ} {x : Fin (k + 1) → E4}

theorem qI_le {i : ℕ} (hi : i ≤ k) (a b : E4) : qI x a i = qI x b i := by simp [qI, hi]

theorem qI_gt {i : ℕ} (hi : k < i) (a : E4) : qI x a i = a := by
  simp [qI, show ¬ i ≤ k by omega]

theorem sI_gt {i : ℕ} (hi : k < i) : sI x i = 2 := by simp [sI, show ¬ i ≤ k by omega]

theorem volume_perp_congr {K1 K2 : Submodule ℝ E4} (hK : K1 = K2) (P : E4 → Prop) :
    volume {w : K1ᗮ | P (w : E4)} = volume {w : K2ᗮ | P (w : E4)} := by
  subst hK
  rfl

theorem mem_perp_of_apexDir {e : E4} (he : IsApexDir x e) :
    e ∈ ((affineSpan ℝ (range x)).direction)ᗮ :=
  (Submodule.mem_orthogonal' _ e).2 fun w hw => he.2 w hw

section Hyp

variable (hsites : LemSites) (hX : PackingSet X) (hc : Chain X x)
include hsites hX hc

theorem qI_sub_mem_dir {i : ℕ} (hi : i ≤ k) (b : E4) :
    qI x b i - x 0 ∈ (affineSpan ℝ (range x)).direction := by
  have h := qI_mem_affineSpan hsites hX hc (a := b) (i := i) (j := k) hi hi
  rw [pre_self] at h
  exact AffineSubspace.vsub_mem_direction h (subset_affineSpan ℝ _ ⟨0, rfl⟩)

theorem finrank_dir (hk : 1 ≤ k) : Module.finrank ℝ (affineSpan ℝ (range x)).direction = k := by
  rw [direction_affineSpan]
  exact (hc.affineIndependent hsites hX hk).finrank_vectorSpan (by simp)

theorem finrank_dir_perp (hk : 1 ≤ k) :
    Module.finrank ℝ ((affineSpan ℝ (range x)).direction)ᗮ = 4 - k := by
  have hD := finrank_dir hsites hX hc hk
  have h4 : Module.finrank ℝ E4 = 4 := by simp [E4]
  have := Submodule.finrank_add_finrank_orthogonal (affineSpan ℝ (range x)).direction
  omega

end Hyp

/-- **Lemma 2.3** for `k = 1`, from Lemma 2.2: let `Ξ` be the volume of a flag, `Ω` the fraction of
the unit 3-sphere of directions at `x₀` along which rays from `x₀` enter the flag, and `Θ` the
fraction of the unit 2-sphere of directions at `q₁` orthogonal to `x₁ − x₀` along which rays from
`q₁` enter the face of the flag opposite `x₀`, as densities with respect to the apex direction for
area on the unit 2-sphere; then `Ξ = D h/24`, `Ω = D h/(4π²) 𝔼 ∫₀¹ λ² dλ/(h² + λ²t²)²` and
`Θ = D/(8π) 𝔼 t⁻³`. (Lean states the densities as the values on the union of the flags over a
measurable set `Γ` of apex directions, with `apexMeas x Γ` the area of `Γ`.) -/
theorem lem_flag_two (hsites : LemSites) (hsm : SmallSet X x) (hk : k = 1) (Γ : Set E4)
    (hΓm : MeasurableSet Γ) (hΓ : ∀ e ∈ Γ, IsApexDir x e) :
    volume.real (⋃ e ∈ Γ, flag x (apex x e)) =
        Vform k (sI x 1) (sI x 2) (sI x 3) (sI x 4) * apexMeas x Γ ∧
      dirFrac (x 0) (⋃ e ∈ Γ, flag x (apex x e)) =
        Ωform k (sI x 1) (sI x 2) (sI x 3) (sI x 4) * apexMeas x Γ ∧
      dirFracPerp (x 1 - x 0) (qI x 0 1) (⋃ e ∈ Γ, flagFace x (apex x e)) =
        Θform k (sI x 1) (sI x 2) (sI x 3) (sI x 4) * apexMeas x Γ := by
  have hX := hsm.packing
  have hc := chain_of_smallSet hsm
  rcases Γ.eq_empty_or_nonempty with rfl | ⟨e0, he0Γ⟩
  · simp [apexMeas, dirFrac, dirFracPerp, dirCone]
  subst hk
  have ha0 : 1 < 4 → IsApexPt x (apex x e0) := fun _ => isApexPt_apex hsites hX hc (hΓ e0 he0Γ)
  have hdim : Module.finrank ℝ ((affineSpan ℝ (range x)).direction)ᗮ = 3 :=
    finrank_dir_perp hsites hX hc le_rfl
  have hdimD : Module.finrank ℝ (affineSpan ℝ (range x)).direction = 1 :=
    finrank_dir hsites hX hc le_rfl
  have hT := apexMeas_eq_toSphere x (by norm_num) hΓm hΓ (by rw [hdim])
  set D := (affineSpan ℝ (range x)).direction with hD
  haveI : Nontrivial Dᗮ := Module.nontrivial_of_finrank_pos (by rw [hdim]; norm_num)
  have hs1 : 0 < sI x 1 := by
    have := sI_strict hsites hX hc (i := 0) (by norm_num)
    rwa [sI_zero] at this
  have hs1' : sI x 1 < 2 := sI_lt_two hsites hX hc (i := 1) le_rfl
  have s2 : sI x 2 = 2 := sI_gt (by norm_num)
  have s3 : sI x 3 = 2 := sI_gt (by norm_num)
  have s4 : sI x 4 = 2 := sI_gt (by norm_num)
  rw [s2, s3, s4]
  set s1 := sI x 1 with hs1def
  set h := √s1 with hhdef
  set ρ := √(2 - s1) with hρdef
  have hh : 0 < h := Real.sqrt_pos.2 hs1
  have hρ : 0 < ρ := Real.sqrt_pos.2 (by linarith)
  set q1 := qI x 0 1 with hq1def
  have hq1a : ∀ a, qI x a 1 = q1 := fun a => qI_le le_rfl a 0
  have hE1n : ‖q1 - x 0‖ = h := by
    have := norm_edge hsites hX hc ha0 (i := 0) (by norm_num)
    rw [qI_zero, sI_zero, sub_zero, hq1a] at this
    exact this
  set e1 := h⁻¹ • (q1 - x 0) with he1def
  have hE1 : q1 - x 0 = h • e1 := by rw [he1def, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
  have hn1 : ‖e1‖ = 1 := by
    rw [he1def, norm_smul, hE1n, norm_inv, Real.norm_of_nonneg hh.le, inv_mul_cancel₀ hh.ne']
  have he1 : e1 ∈ D := D.smul_mem _ (by rw [← hq1a 0]; exact qI_sub_mem_dir hsites hX hc le_rfl 0)
  have hΓ' : ∀ e ∈ Γ, ‖e‖ = 1 ∧ e ∈ Dᗮ := fun e he => ⟨(hΓ e he).1, mem_perp_of_apexDir (hΓ e he)⟩
  have hapex : ∀ e, apex x e - q1 = ρ • e := by
    intro e
    unfold apex
    rw [add_sub_cancel_left]
  have hflag : ∀ e, flag x (apex x e) = flagS (x 0) (h • e1) (ρ • e) 0 0 := by
    intro e
    rw [flag_eq_flagS, qI_zero, hq1a, qI_gt (by norm_num : 1 < 2), qI_gt (by norm_num : 1 < 3),
      qI_gt (by norm_num : 1 < 4), sub_self, hapex, ← hE1]
  have hface : ∀ e, flagFace x (apex x e) = faceF q1 (ρ • e) 0 0 := by
    intro e
    rw [flagFace_eq_faceF, hq1a, qI_gt (by norm_num : 1 < 2), qI_gt (by norm_num : 1 < 3),
      qI_gt (by norm_num : 1 < 4), sub_self, hapex]
  have hU : (⋃ e ∈ Γ, flag x (apex x e)) = U1 (x 0) e1 h ρ Γ := by simp only [U1, hflag]
  have hK : (⋃ e ∈ Γ, flagFace x (apex x e)) = ⋃ e ∈ Γ, faceF q1 (ρ • e) 0 0 := by
    simp only [hface]
  have hon : Orthonormal ℝ ![e1] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i; fin_cases j
    simp [real_inner_self_eq_norm_sq, hn1]
  obtain ⟨Φ, hΦ, hΦv⟩ := exists_frame_equiv (L := D) (n := 1) hdimD ![e1] hon
    (fun i => by fin_cases i; exact he1)
  set κ : ℝ ≃ᵐ D := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans Φ with hκdef
  have hκ : MeasurePreserving κ volume volume := hΦ.comp (volume_preserving_funUnique (Fin 1)
      ℝ).symm
  have hκv : ∀ c : ℝ, ((κ c : D) : E4) = c • e1 := by
    intro c
    have : κ c = Φ (fun _ => c) := rfl
    rw [this, hΦv]
    simp
  have hs : MeasurableSet (dirSet D Γ) := hΓm.preimage measurable_subtype_coe
  have hset : {e : ↥(sphere (0 : Dᗮ) 1) | (e : Dᗮ) ∈ dirSet D Γ} =
      {e : ↥(sphere (0 : Dᗮ) 1) | ((e : Dᗮ) : E4) ∈ Γ} := rfl
  set T := (volume : Measure Dᗮ).toSphere {e | ((e : Dᗮ) : E4) ∈ Γ} with hTdef
  have hcast : ((4 : ℝ) - ((1 : ℕ) : ℝ)) = 3 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · -- the volume
    have hv := volume_of_profile' D κ hκ hs (measurableSet_PX1 h ρ)
      (T := shift (x 0) (U1 (x 0) e1 h ρ Γ))
      (fun c w hw => by rw [hκv]; exact mem_U1 he1 hn1 hh hρ hΓ' c w hw)
    rw [hdim, lintegral_PX1 hh hρ, hset] at hv
    rw [hU, measureReal_def, ← volume_shift (x 0) (U1 (x 0) e1 h ρ Γ), hv, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), hT]
    unfold Vform Dfun
    simp only [if_pos]
    rw [measureReal_def]
    ring
  · -- the fraction Ω
    unfold dirFrac
    rw [hU, dirCone_eq]
    have hv := volume_of_profile' D κ hκ hs (measurableSet_Q1 h ρ)
      (T := cone0 (shift (x 0) (U1 (x 0) e1 h ρ Γ)) ∩ ball 0 1)
      (fun c w hw => by rw [hκv]; exact mem_cone1 he1 hn1 hh hρ hΓ' c w hw)
    rw [hdim, lintegral_subgraph1 (measurableSet_Q1 h ρ) (fun q hq => hq.2.1.le),
      volume_model_one hh hρ, hset] at hv
    have hIΩ : IΩ s1 2 2 2 = Etri fun u v => ∫ l in (0 : ℝ)..1, l ^ 2 / Kq h ρ 0 0 l u v ^ 2 := by
      unfold IΩ
      congr 1
      funext u v
      congr 1
      funext l
      unfold Kq Tq tt
      rw [hhdef, hρdef, sub_self, zero_mul, zero_mul, add_zero, add_zero, Real.sq_sqrt hs1.le,
        Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 2 - s1)]
      ring
    rw [measureReal_def, hv, measureReal_def, volume_ball_E4, ENNReal.toReal_mul,
        ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by have := Etri_nonneg (φ := fun u v => ∫ l in (0 : ℝ)..1,
        l ^ 2 / Kq h ρ 0 0 l u v ^ 2) (fun u v => intervalIntegral.integral_nonneg zero_le_one
          (fun l _ => div_nonneg (sq_nonneg l) (sq_nonneg _))); positivity),
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat, hT, measureReal_def]
    unfold Ωform Dfun
    simp only [if_pos]
    rw [hIΩ]
    have hpi : π ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  · -- the fraction Θ
    have hx : x 1 - x 0 = (2 * h) • e1 := by
      have e : x 1 - x 0 = (2 : ℝ) • (q1 - x 0) := by
        rw [hq1def, qI_one x le_rfl 0, midpoint_sub_left']
        module
      rw [e, hE1, smul_smul]
    have hn0 : x 1 - x 0 ≠ 0 := by
      rw [hx]
      refine smul_ne_zero (by positivity) ?_
      intro h0
      rw [h0, norm_zero] at hn1
      exact zero_ne_one hn1
    have hn0D : x 1 - x 0 ∈ D := by
      have := qI_sub_mem_dir hsites hX hc (i := 1) le_rfl 0
      rw [← hq1def] at this
      rw [hx, ← smul_smul]
      exact D.smul_mem _ (by rw [← hE1]; exact this)
    have hDspan : D = Submodule.span ℝ {x 1 - x 0} :=
      (Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).2 hn0D)
        (by rw [hdimD, finrank_span_singleton hn0])).symm
    have hΓθ : ∀ e ∈ Γ, ‖e‖ = 1 ∧ e ∈ perpSp (x 1 - x 0) := by
      intro e he
      refine ⟨(hΓ e he).1, ?_⟩
      have := (hΓ' e he).2
      rw [hDspan] at this
      exact this
    unfold dirFracPerp
    rw [hK]
    change volume.real (coneSet (x 1 - x 0) q1 (⋃ e ∈ Γ, faceF q1 (ρ • e) 0 0)) / _ = _
    rw [measureReal_def, volume_coneSet_one hn0 hρ hΓθ, measureReal_def, volume_ball_perp hn0]
    have key : volume {w : ((affineSpan ℝ (range x)).direction)ᗮ |
        ∃ e ∈ Γ, ∃ t ∈ Ioo (0 : ℝ) 1, (w : E4) = t • e} =
        volume {w : perpSp (x 1 - x 0) | ∃ e ∈ Γ, ∃ t ∈ Ioo (0 : ℝ) 1, (w : E4) = t • e} :=
      volume_perp_congr hDspan (fun y => ∃ e ∈ Γ, ∃ t ∈ Ioo (0 : ℝ) 1, y = t • e)
    unfold apexMeas
    rw [measureReal_def, key, hcast]
    unfold Θform Dfun IΘ
    simp only [if_pos]
    have htt : (fun u v => tt s1 2 2 2 u v ^ (-3 : ℤ)) = fun _ _ => ρ ^ (-3 : ℤ) := by
      funext u v
      unfold tt
      rw [sub_self, zero_mul, zero_mul, add_zero, add_zero]
    rw [htt, Etri_const, ENNReal.toReal_ofReal (by positivity)]
    have hpi : π ≠ 0 := Real.pi_ne_zero
    rw [zpow_neg, zpow_ofNat]
    field_simp
    ring

end

end D4Packing.Voronoi
