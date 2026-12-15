/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Voronoi.FlagTwoSites

/-!
# Lemma 2.3 for orders of three sites

The case `k = 2` of Lemma 2.3 as stated in `StatedOnly.LemFlag`, from Lemma 2.2 (`LemSites`): the
volume and the two fractions of directions of the flags of an order of three sites, as densities
with respect to length on the unit circle of apex directions.
-/

namespace D4Packing.Voronoi

open MeasureTheory Metric Set Real D4Packing.CellBounds D4Packing.PackingBounds

noncomputable section

variable {X : Set E4} {k : ℕ} {x : Fin (k + 1) → E4}

/-- **Lemma 2.3** for `k = 2`, from Lemma 2.2: let `Ξ` be the volume of a flag, `Ω` the fraction of
the unit 3-sphere of directions at `x₀` along which rays from `x₀` enter the flag, and `Θ` the
fraction of the unit 2-sphere of directions at `q₁` orthogonal to `x₁ − x₀` along which rays from
`q₁` enter the face of the flag opposite `x₀`, as densities with respect to the apex direction for
length on the unit circle; then `Ξ = D h/24`, `Ω = D h/(4π²) 𝔼 ∫₀¹ λ² dλ/(h² + λ²t²)²` and
`Θ = D/(8π) 𝔼 t⁻³`. (Lean states the densities as the values on the union of the flags over a
measurable set `Γ` of apex directions, with `apexMeas x Γ` the length of `Γ`.) -/
theorem lem_flag_three (hsites : LemSites) (hsm : SmallSet X x) (hk : k = 2) (Γ : Set E4)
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
  have ha0 : 2 < 4 → IsApexPt x (apex x e0) := fun _ => isApexPt_apex hsites hX hc (hΓ e0 he0Γ)
  have hdim : Module.finrank ℝ ((affineSpan ℝ (range x)).direction)ᗮ = 2 :=
    finrank_dir_perp hsites hX hc (by norm_num)
  have hdimD : Module.finrank ℝ (affineSpan ℝ (range x)).direction = 2 :=
    finrank_dir hsites hX hc (by norm_num)
  have hT := apexMeas_eq_toSphere x (by norm_num) hΓm hΓ (by rw [hdim])
  set D := (affineSpan ℝ (range x)).direction with hD
  haveI : Nontrivial Dᗮ := Module.nontrivial_of_finrank_pos (by rw [hdim]; norm_num)
  have hs1 : 0 < sI x 1 := by
    have := sI_strict hsites hX hc (i := 0) (by norm_num)
    rwa [sI_zero] at this
  have hs12 : sI x 1 < sI x 2 := sI_strict hsites hX hc (i := 1) (by norm_num)
  have hs2' : sI x 2 < 2 := sI_lt_two hsites hX hc (i := 2) le_rfl
  have s3 : sI x 3 = 2 := sI_gt (by norm_num)
  have s4 : sI x 4 = 2 := sI_gt (by norm_num)
  rw [s3, s4]
  set s1 := sI x 1 with hs1def
  set s2 := sI x 2 with hs2def
  set h := √s1 with hhdef
  set f2 := √(s2 - s1) with hf2def
  set ρ := √(2 - s2) with hρdef
  have hh : 0 < h := Real.sqrt_pos.2 hs1
  have h2 : 0 < f2 := Real.sqrt_pos.2 (by linarith)
  have hρ : 0 < ρ := Real.sqrt_pos.2 (by linarith)
  set q1 := qI x 0 1 with hq1def
  set q2 := qI x 0 2 with hq2def
  have hq1a : ∀ a, qI x a 1 = q1 := fun a => qI_le (by norm_num) a 0
  have hq2a : ∀ a, qI x a 2 = q2 := fun a => qI_le le_rfl a 0
  have hE1n : ‖q1 - x 0‖ = h := by
    have := norm_edge hsites hX hc ha0 (i := 0) (by norm_num)
    rw [qI_zero, sI_zero, sub_zero, hq1a] at this
    exact this
  have hE2n : ‖q2 - q1‖ = f2 := by
    have := norm_edge hsites hX hc ha0 (i := 1) (by norm_num)
    rw [hq1a, hq2a] at this
    exact this
  have hE12 : inner ℝ (q1 - x 0) (q2 - q1) = (0 : ℝ) := by
    have := inner_edge_edge hsites hX hc ha0 (i := 0) (j := 1) (by norm_num) (by norm_num)
    rw [qI_zero, hq1a, hq2a] at this
    exact this
  set e1 := h⁻¹ • (q1 - x 0) with he1def
  set e2 := f2⁻¹ • (q2 - q1) with he2def
  have hE1 : q1 - x 0 = h • e1 := by rw [he1def, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
  have hE2 : q2 - q1 = f2 • e2 := by rw [he2def, smul_smul, mul_inv_cancel₀ h2.ne', one_smul]
  have hn1 : ‖e1‖ = 1 := by
    rw [he1def, norm_smul, hE1n, norm_inv, Real.norm_of_nonneg hh.le, inv_mul_cancel₀ hh.ne']
  have hn2 : ‖e2‖ = 1 := by
    rw [he2def, norm_smul, hE2n, norm_inv, Real.norm_of_nonneg h2.le, inv_mul_cancel₀ h2.ne']
  have h12 : inner ℝ e1 e2 = (0 : ℝ) := by
    rw [he1def, he2def, real_inner_smul_left, real_inner_smul_right, hE12, mul_zero, mul_zero]
  have hm1 : q1 - x 0 ∈ D := by rw [← hq1a 0]; exact qI_sub_mem_dir hsites hX hc (by norm_num) 0
  have hm2 : q2 - x 0 ∈ D := by rw [← hq2a 0]; exact qI_sub_mem_dir hsites hX hc le_rfl 0
  have he1 : e1 ∈ D := D.smul_mem _ hm1
  have he2 : e2 ∈ D := by
    refine D.smul_mem _ ?_
    rw [show q2 - q1 = (q2 - x 0) - (q1 - x 0) by abel]
    exact D.sub_mem hm2 hm1
  have hΓ' : ∀ e ∈ Γ, ‖e‖ = 1 ∧ e ∈ Dᗮ := fun e he => ⟨(hΓ e he).1, mem_perp_of_apexDir (hΓ e he)⟩
  have hapex : ∀ e, apex x e - q2 = ρ • e := by
    intro e
    unfold apex
    rw [add_sub_cancel_left]
  have hflag : ∀ e, flag x (apex x e) = flagS (x 0) (h • e1) (f2 • e2) (ρ • e) 0 := by
    intro e
    rw [flag_eq_flagS, qI_zero, hq1a, hq2a, qI_gt (by norm_num : 2 < 3),
      qI_gt (by norm_num : 2 < 4), sub_self, hapex, ← hE1, ← hE2]
  have hface : ∀ e, flagFace x (apex x e) = faceF q1 (f2 • e2) (ρ • e) 0 := by
    intro e
    rw [flagFace_eq_faceF, hq1a, hq2a, qI_gt (by norm_num : 2 < 3),
      qI_gt (by norm_num : 2 < 4), sub_self, hapex, ← hE2]
  have hU : (⋃ e ∈ Γ, flag x (apex x e)) = U2 (x 0) e1 e2 h f2 ρ Γ := by simp only [U2, hflag]
  have hK : (⋃ e ∈ Γ, flagFace x (apex x e)) = ⋃ e ∈ Γ, faceF q1 (f2 • e2) (ρ • e) 0 := by
    simp only [hface]
  have hon : Orthonormal ℝ ![e1, e2] := by
    rw [orthonormal_iff_ite]
    intro i j
    have h21 : inner ℝ e2 e1 = (0 : ℝ) := by rw [real_inner_comm]; exact h12
    fin_cases i <;> fin_cases j <;> simp [real_inner_self_eq_norm_sq, hn1, hn2, h12, h21]
  obtain ⟨Φ, hΦ, hΦv⟩ := exists_frame_equiv (L := D) (n := 2) hdimD ![e1, e2] hon
    (fun i => by fin_cases i; exacts [he1, he2])
  set κ : ℝ × ℝ ≃ᵐ D := MeasurableEquiv.finTwoArrow.symm.trans Φ with hκdef
  have hκ : MeasurePreserving κ volume volume := hΦ.comp (volume_preserving_finTwoArrow ℝ).symm
  have hκv : ∀ p : ℝ × ℝ, ((κ p : D) : E4) = p.1 • e1 + p.2 • e2 := by
    intro p
    have : κ p = Φ (MeasurableEquiv.finTwoArrow.symm p) := rfl
    rw [this, hΦv, Fin.sum_univ_two]
    simp
  have hs : MeasurableSet (dirSet D Γ) := hΓm.preimage measurable_subtype_coe
  have hset : {e : ↥(sphere (0 : Dᗮ) 1) | (e : Dᗮ) ∈ dirSet D Γ} =
      {e : ↥(sphere (0 : Dᗮ) 1) | ((e : Dᗮ) : E4) ∈ Γ} := rfl
  have htt : ∀ u v : ℝ, tt s1 s2 2 2 u v ^ 2 = Tq f2 ρ 0 u v := by
    intro u v
    unfold tt Tq
    rw [hf2def, hρdef, sub_self, zero_mul, add_zero, Real.sq_sqrt (by nlinarith [sq_nonneg u]),
      Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    ring
  have hD2 : Dfun 2 s1 s2 2 2 = f2 * ρ ^ 2 := by
    unfold Dfun
    rw [if_neg (by norm_num), if_pos rfl]
  have hcast : ((4 : ℝ) - ((2 : ℕ) : ℝ)) = 2 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · -- the volume
    have hv := volume_of_profile' D κ hκ hs (measurableSet_PX2 h f2 ρ)
      (T := shift (x 0) (U2 (x 0) e1 e2 h f2 ρ Γ))
      (fun p w hw => by rw [hκv]; exact mem_U2 he1 he2 hn1 hn2 h12 hh h2 hρ hΓ' p.1 p.2 w hw)
    rw [hdim, lintegral_PX2 hh h2 hρ, hset] at hv
    rw [hU, measureReal_def, ← volume_shift (x 0) (U2 (x 0) e1 e2 h f2 ρ Γ), hv, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), hT]
    unfold Vform
    rw [hD2, measureReal_def]
    ring
  · -- the fraction Ω
    unfold dirFrac
    rw [hU, dirCone_eq]
    have hv := volume_of_profile' D κ hκ hs (measurableSet_Q2 h f2 ρ)
      (T := cone0 (shift (x 0) (U2 (x 0) e1 e2 h f2 ρ Γ)) ∩ ball 0 1)
      (fun p w hw => by rw [hκv]; exact mem_cone2 he1 he2 hn1 hn2 h12 hh h2 hρ hΓ' p.1 p.2 w hw)
    rw [hdim, lintegral_subgraph2 (measurableSet_Q2 h f2 ρ) (fun q hq => hq.2.2.2.1),
      volume_model_two hh h2 hρ, hset] at hv
    have hIΩ : IΩ s1 s2 2 2 = Etri fun u v => ∫ l in (0 : ℝ)..1, l ^ 2 / Kq h f2 ρ 0 l u v ^ 2 := by
      unfold IΩ
      congr 1
      funext u v
      congr 1
      funext l
      unfold Kq
      rw [htt, hhdef, Real.sq_sqrt hs1.le]
    rw [measureReal_def, hv, measureReal_def, volume_ball_E4, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by have := Etri_nonneg (φ := fun u v => ∫ l in (0 : ℝ)..1,
        l ^ 2 / Kq h f2 ρ 0 l u v ^ 2) (fun u v => intervalIntegral.integral_nonneg zero_le_one
          (fun l _ => div_nonneg (sq_nonneg l) (sq_nonneg _))); positivity),
      ENNReal.toReal_ofReal (by positivity), hT, measureReal_def]
    unfold Ωform
    rw [hD2, hIΩ]
    have hpi : π ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  · -- the fraction Θ
    have hx : x 1 - x 0 = (2 * h) • e1 := by
      have e : x 1 - x 0 = (2 : ℝ) • (q1 - x 0) := by
        rw [hq1def, qI_one x (by norm_num) 0, midpoint_sub_left']
        module
      rw [e, hE1, smul_smul]
    have hn0 : x 1 - x 0 ≠ 0 := by
      rw [hx]
      refine smul_ne_zero (by positivity) ?_
      intro h0
      rw [h0, norm_zero] at hn1
      exact zero_ne_one hn1
    have hspan : x 1 - x 0 ∈ Submodule.span ℝ {e1} := by
      rw [hx]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e1)
    unfold dirFracPerp
    rw [hK]
    change volume.real (coneSet (x 1 - x 0) q1 (⋃ e ∈ Γ, faceF q1 (f2 • e2) (ρ • e) 0)) / _ = _
    have hv := volume_of_profile' D κ hκ hs (measurableSet_Q3 f2 ρ)
      (T := liftB (x 1 - x 0) e1 (coneSet (x 1 - x 0) q1 (⋃ e ∈ Γ, faceF q1 (f2 • e2) (ρ • e) 0)))
      (fun p w hw => by
        rw [hκv]
        exact mem_liftB_face he1 he2 hn1 hn2 h12 hh h2 hρ hΓ' (x 1 - x 0) q1 hx p.1 p.2 w hw)
    rw [hdim, lintegral_subgraph2 (measurableSet_Q3 f2 ρ) (fun q hq => hq.2.2.2.1),
      volume_model_theta h2 hρ, hset, volume_liftB hn1 hspan hn0] at hv
    have hIΘ : IΘ s1 s2 2 2 = Etri fun u v => √(Tq f2 ρ 0 u v) ^ (-3 : ℤ) := by
      unfold IΘ
      congr 1
      funext u v
      rw [← htt, Real.sqrt_sq (by unfold tt; positivity)]
    have hEθ : 0 ≤ Etri fun u v => √(Tq f2 ρ 0 u v) ^ (-3 : ℤ) :=
      Etri_nonneg fun u v => zpow_nonneg (Real.sqrt_nonneg _) _
    rw [measureReal_def, hv, measureReal_def, volume_ball_perp hn0, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (mul_nonneg (by positivity) hEθ),
      ENNReal.toReal_ofReal (by positivity), hT, measureReal_def]
    unfold Θform
    rw [hD2, hIΘ]
    have hpi : π ≠ 0 := Real.pi_ne_zero
    field_simp
    ring

end

end D4Packing.Voronoi
