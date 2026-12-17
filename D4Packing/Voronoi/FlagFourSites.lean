/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Voronoi.ApexThree

/-!
# Lemma 2.3 for orders of four sites

The case `k = 3` of Lemma 2.3 as stated in `StatedOnly.LemFlag`, from Lemma 2.2: for every set `Γ`
of apex directions, the union of the flags (and of their faces opposite `x₀`) with apex direction in
`Γ` has volume and fractions `Ξ`, `Ω`, `Θ` times `apexMeas x Γ`, here the number of elements of
`Γ`.
-/

namespace D4Packing.Voronoi

open MeasureTheory Metric Set Real D4Packing.CellBounds D4Packing.PackingBounds

variable {X : Set E4} {k : ℕ} {x : Fin (k + 1) → E4}

theorem dirCone_union (c : E4) (A B : Set E4) : dirCone c (A ∪ B) = dirCone c A ∪ dirCone c B := by
  ext w
  simp only [dirCone, mem_ofPred_eq, mem_union]
  constructor
  · rintro ⟨t, ht, h | h⟩
    · exact Or.inl ⟨t, ht, h⟩
    · exact Or.inr ⟨t, ht, h⟩
  · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
    · exact ⟨t, ht, Or.inl h⟩
    · exact ⟨t, ht, Or.inr h⟩

theorem coneSet_union (n0 c : E4) (A B : Set E4) :
    coneSet n0 c (A ∪ B) = coneSet n0 c A ∪ coneSet n0 c B := by
  ext w
  simp only [coneSet, mem_ofPred_eq, mem_union]
  constructor
  · rintro ⟨hw, t, ht, h | h⟩
    · exact Or.inl ⟨hw, t, ht, h⟩
    · exact Or.inr ⟨hw, t, ht, h⟩
  · rintro (⟨hw, t, ht, h⟩ | ⟨hw, t, ht, h⟩)
    · exact ⟨hw, t, ht, Or.inl h⟩
    · exact ⟨hw, t, ht, Or.inr h⟩

theorem isCompact_flag (x : Fin (k + 1) → E4) (a : E4) : IsCompact (flag x a) := by
  unfold flag
  exact (Set.toFinite _).isCompact_convexHull ℝ

theorem isCompact_flagFace (x : Fin (k + 1) → E4) (a : E4) : IsCompact (flagFace x a) := by
  unfold flagFace
  exact (Set.toFinite _).isCompact_convexHull ℝ

theorem measurableSet_dirCone_flag (x : Fin (k + 1) → E4) (a : E4) :
    MeasurableSet (dirCone (x 0) (flag x a) ∩ ball 0 1) :=
  (measurableSet_cone0 (star_shift_of_convex (convex_convexHull ℝ _) (x0_mem_flag x a))
    (measurableSet_shift _ (isCompact_flag x a).isClosed.measurableSet)).inter measurableSet_ball

/-- The cone of a closed convex set `G ∋ c` in `n₀^⊥`, cut by the unit ball, is measurable. -/
theorem measurableSet_coneSet (n0 c : E4) {G : Set E4} (hG : Convex ℝ G) (hGc : IsClosed G)
    (hc : c ∈ G) : MeasurableSet (coneSet n0 c G) := by
  set K' : Set (perpSp n0) := {w | c + (w : E4) ∈ G} with hK'
  have e : coneSet n0 c G = ball 0 1 ∩ cone0 K' := by
    ext w
    simp only [coneSet, mem_ofPred_eq, mem_inter_iff, mem_ball_zero_iff, cone0, hK',
      Submodule.coe_smul]
  have hstar : Star0 K' := by
    intro v hv θ h0 h1
    simp only [hK', mem_ofPred_eq, Submodule.coe_smul] at hv ⊢
    have := hG hc hv (by linarith : (0 : ℝ) ≤ 1 - θ) h0.le (by ring)
    convert this using 1
    module
  have hm : MeasurableSet K' :=
    (hGc.preimage (continuous_const.add continuous_subtype_val)).measurableSet
  rw [e]
  exact measurableSet_ball.inter (measurableSet_cone0 hstar hm)

section Hyp

variable (hsites : LemSites) (hX : PackingSet X) (hc : Chain X x)
include hsites hX hc

theorem inner_qI_apexDir {e : E4} (he : IsApexDir x e) {i : ℕ} (hi : i ≤ k) (b : E4) :
    inner ℝ (qI x b i - x 0) e = 0 := by
  have h := qI_mem_affineSpan hsites hX hc (a := b) (i := i) (j := k) hi hi
  rw [pre_self] at h
  have hd := AffineSubspace.vsub_mem_direction h (subset_affineSpan ℝ _ ⟨0, rfl⟩)
  rw [real_inner_comm]
  exact he.2 _ hd

theorem finrank_perp_three (hk : k = 3) :
    Module.finrank ℝ ((affineSpan ℝ (range x)).direction)ᗮ = 1 := by
  have hD3 : Module.finrank ℝ (affineSpan ℝ (range x)).direction = 3 := by
    rw [direction_affineSpan]
    exact (hc.affineIndependent hsites hX (by omega)).finrank_vectorSpan (by simp [hk])
  have h4 : Module.finrank ℝ E4 = 4 := by simp [E4]
  have := Submodule.finrank_add_finrank_orthogonal (affineSpan ℝ (range x)).direction
  omega

/-- For four sites, `apexMeas` of one apex direction is `1`, and of two opposite ones `2`. -/
theorem apexMeas_three (hk : k = 3) {e0 : E4} (he0 : IsApexDir x e0) :
    apexMeas x {e0} = 1 ∧ apexMeas x {e0, -e0} = 2 := by
  set D := (affineSpan ℝ (range x)).direction with hD
  have me : e0 ∈ Dᗮ := (Submodule.mem_orthogonal' D e0).2 fun w hw => he0.2 w hw
  obtain ⟨Φ, hΦ, hΦt⟩ := exists_line_equiv (finrank_perp_three hsites hX hc hk) me he0.1
  have hne0 : e0 ≠ 0 := fun h => by have := he0.1; rw [h, norm_zero] at this; exact zero_ne_one this
  have hinj : ∀ t s : ℝ, t • e0 = s • e0 ↔ t = s :=
    fun t s => ⟨fun h => smul_left_injective ℝ hne0 h, fun h => h ▸ rfl⟩
  have hk' : (4 - k : ℝ) = 1 := by subst hk; norm_num
  have pre1 : Φ ⁻¹' {w : Dᗮ | ∃ e ∈ ({e0} : Set E4), ∃ t ∈ Ioo (0 : ℝ) 1, (w : E4) = t • e} =
      Ioo 0 1 := by
    ext t
    rw [mem_preimage]
    change (∃ e ∈ ({e0} : Set E4), ∃ s ∈ Ioo (0 : ℝ) 1, ((Φ t : Dᗮ) : E4) = s • e) ↔ t ∈ Ioo 0 1
    rw [hΦt]
    simp only [mem_singleton_iff, exists_eq_left, hinj]
    exact ⟨fun ⟨s, hs, h⟩ => h ▸ hs, fun h => ⟨t, h, rfl⟩⟩
  have pre2 : Φ ⁻¹' {w : Dᗮ | ∃ e ∈ ({e0, -e0} : Set E4), ∃ t ∈ Ioo (0 : ℝ) 1, (w : E4) = t • e} =
      Ioo 0 1 ∪ Ioo (-1) 0 := by
    ext t
    rw [mem_preimage]
    change (∃ e ∈ ({e0, -e0} : Set E4), ∃ s ∈ Ioo (0 : ℝ) 1, ((Φ t : Dᗮ) : E4) = s • e) ↔ _
    rw [hΦt]
    simp only [mem_insert_iff, mem_singleton_iff, mem_union, mem_Ioo]
    constructor
    · rintro ⟨e, rfl | rfl, s, hs, h⟩
      · rw [hinj] at h
        subst h
        exact Or.inl hs
      · rw [smul_neg, ← neg_smul, hinj] at h
        subst h
        exact Or.inr ⟨by linarith [hs.2], by linarith [hs.1]⟩
    · rintro (h | h)
      · exact ⟨e0, Or.inl rfl, t, h, rfl⟩
      · refine ⟨-e0, Or.inr rfl, -t, ⟨by linarith [h.2], by linarith [h.1]⟩, ?_⟩
        rw [neg_smul_neg]
  constructor
  · unfold apexMeas
    rw [hk', one_mul, measureReal_def, ← hΦ.measure_preimage_equiv, pre1, Real.volume_Ioo]
    norm_num
  · unfold apexMeas
    rw [hk', one_mul, measureReal_def, ← hΦ.measure_preimage_equiv, pre2,
      measure_union (Set.disjoint_left.2 fun t h1 h2 => by linarith [h1.1, h2.2]) measurableSet_Ioo]
    · rw [Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num

end Hyp

/-- **Lemma 2.3** for `k = 3`, from Lemma 2.2: let `Ξ` be the volume of a flag, `Ω` the fraction of
the unit 3-sphere of directions at `x₀` along which rays from `x₀` enter the flag, and `Θ` the
fraction of the unit 2-sphere of directions at `q₁` orthogonal to `x₁ − x₀` along which rays from
`q₁` enter the face of the flag opposite `x₀`, as densities with respect to the apex direction for
counting measure; then `Ξ = D h/24`, `Ω = D h/(4π²) 𝔼 ∫₀¹ λ² dλ/(h² + λ²t²)²` and
`Θ = D/(8π) 𝔼 t⁻³`. (Lean states the densities as the values on the union of the flags over a set
`Γ` of apex directions, with `apexMeas x Γ` the number of elements of `Γ`; `Γ` need not be
measurable.) -/
theorem lem_flag_four (hsites : LemSites) (hsm : SmallSet X x) (hk : k = 3) (Γ : Set E4)
    (hΓ : ∀ e ∈ Γ, IsApexDir x e) :
    volume.real (⋃ e ∈ Γ, flag x (apex x e)) =
        Vform k (sI x 1) (sI x 2) (sI x 3) (sI x 4) * apexMeas x Γ ∧
      dirFrac (x 0) (⋃ e ∈ Γ, flag x (apex x e)) =
        Ωform k (sI x 1) (sI x 2) (sI x 3) (sI x 4) * apexMeas x Γ ∧
      dirFracPerp (x 1 - x 0) (qI x 0 1) (⋃ e ∈ Γ, flagFace x (apex x e)) =
        Θform k (sI x 1) (sI x 2) (sI x 3) (sI x 4) * apexMeas x Γ := by
  have hX := hsm.packing
  have hc := chain_of_smallSet hsm
  have one : ∀ e, IsApexDir x e →
      volume.real (flag x (apex x e)) = Vform k (sI x 1) (sI x 2) (sI x 3) (sI x 4) ∧
      dirFrac (x 0) (flag x (apex x e)) = Ωform k (sI x 1) (sI x 2) (sI x 3) (sI x 4) ∧
      dirFracPerp (x 1 - x 0) (qI x 0 1) (flagFace x (apex x e)) =
        Θform k (sI x 1) (sI x 2) (sI x 3) (sI x 4) := by
    intro e he
    have ha : k < 4 → IsApexPt x (apex x e) := fun _ => isApexPt_apex hsites hX hc he
    have hq : qI x 0 1 = qI x (apex x e) 1 := by rw [qI_one x (by omega), qI_one x (by omega)]
    rw [hq]
    exact ⟨volume_real_flag hsites hX hc ha (by omega), dirFrac_flag hsites hX hc ha (by omega),
      dirFracPerp_flagFace hsites hX hc ha (by omega)⟩
  rcases Γ.eq_empty_or_nonempty with rfl | ⟨e0, he0Γ⟩
  · simp [apexMeas, dirFrac, dirFracPerp, dirCone]
  have he0 := hΓ e0 he0Γ
  obtain ⟨m1, m2⟩ := apexMeas_three hsites hX hc hk he0
  by_cases hm : -e0 ∈ Γ
  · have hΓ2 : Γ = {e0, -e0} := by
      ext e
      simp only [mem_insert_iff, mem_singleton_iff]
      constructor
      · intro he
        exact apexDir_eq_or_neg hsites hX hc hk he0 (hΓ e he)
      · rintro (rfl | rfl)
        · exact he0Γ
        · exact hm
    subst hΓ2
    simp only [biUnion_insert, biUnion_singleton]
    rw [m2]
    obtain ⟨V1, Ω1, Θ1⟩ := one e0 he0
    obtain ⟨V2, Ω2, Θ2⟩ := one (-e0) (isApexDir_neg he0)
    have hne0 : e0 ≠ 0 := fun h => by
      have := he0.1
      rw [h, norm_zero] at this
      exact zero_ne_one this
    have H1 := flag_halfspace hsites hX hc (by omega) he0
    have H2 := flag_halfspace hsites hX hc (by omega) (isApexDir_neg he0)
    refine ⟨?_, ?_, ?_⟩
    · have hs : ∀ K : Set E4, volume.real K = volume.real (shift (x 0) K) := fun K => by
        rw [measureReal_def, measureReal_def, volume_shift]
      rw [hs, show shift (x 0) (flag x (apex x e0) ∪ flag x (apex x (-e0))) =
          shift (x 0) (flag x (apex x e0)) ∪ shift (x 0) (flag x (apex x (-e0))) from rfl,
        measureReal_union_halfspaces volume
          (measurableSet_shift _ (isCompact_flag x _).isClosed.measurableSet) hne0 ?_ ?_ ?_ ?_,
        ← hs, ← hs, V1, V2]
      · ring
      · intro w hw
        have := H1 _ hw
        rwa [add_sub_cancel_left] at this
      · intro w hw
        have := H2 _ hw
        rw [add_sub_cancel_left, inner_neg_right] at this
        linarith
      · rw [volume_shift]
        exact (isCompact_flag x _).measure_lt_top.ne
      · rw [volume_shift]
        exact (isCompact_flag x _).measure_lt_top.ne
    · unfold dirFrac at Ω1 Ω2 ⊢
      rw [dirCone_union, union_inter_distrib_right,
        measureReal_union_halfspaces volume (measurableSet_dirCone_flag x _) hne0 ?_ ?_ ?_ ?_,
        add_div, Ω1, Ω2]
      · ring
      · intro w hw
        exact dirCone_halfspace H1 w hw.1
      · intro w hw
        have := dirCone_halfspace H2 w hw.1
        rw [inner_neg_right] at this
        linarith
      · exact ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
      · exact ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
    · have hdir : x 1 - x 0 ∈ (affineSpan ℝ (range x)).direction :=
        AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ ⟨1, rfl⟩)
          (subset_affineSpan ℝ _ ⟨0, rfl⟩)
      have mem : e0 ∈ perpSp (x 1 - x 0) := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
        exact he0.2 _ hdir
      set nE : perpSp (x 1 - x 0) := ⟨e0, mem⟩ with hnEdef
      have hnE : nE ≠ 0 := fun h => hne0 (congrArg Subtype.val h)
      have hq1 : inner ℝ (qI x 0 1 - x 0) e0 = 0 := inner_qI_apexDir hsites hX hc he0 (by omega) 0
      have q1mem : ∀ e, qI x 0 1 ∈ flagFace x (apex x e) := fun e => by
        rw [qI_one x (by omega)]
        exact mid_mem_flagFace x (by omega) _
      have hw0 : ∀ n : E4, inner ℝ (qI x 0 1 - x 0) n = 0 → ∀ (K : Set E4),
          (∀ y ∈ K, 0 ≤ inner ℝ (y - x 0) n) →
          ∀ w ∈ coneSet (x 1 - x 0) (qI x 0 1) K, 0 ≤ inner ℝ (w : E4) n := by
        rintro n hn K hK w ⟨-, t, ht, hw⟩
        have := hK _ hw
        rw [show qI x 0 1 + t • (w : E4) - x 0 = (qI x 0 1 - x 0) + t • (w : E4) by abel,
          inner_add_left, hn, zero_add, real_inner_smul_left] at this
        exact (mul_nonneg_iff_of_pos_left ht).1 this
      unfold dirFracPerp at Θ1 Θ2 ⊢
      change volume.real (coneSet (x 1 - x 0) (qI x 0 1) _) / _ = _ at Θ1 Θ2
      change volume.real (coneSet (x 1 - x 0) (qI x 0 1) _) / _ = _
      rw [coneSet_union, measureReal_union_halfspaces volume
          (measurableSet_coneSet (G :=
              flagFace x (apex x (-e0))) _ _ (convex_convexHull ℝ _)
              (isCompact_flagFace x _).isClosed
            (q1mem (-e0))) hnE ?_ ?_ ?_ ?_, add_div, Θ1, Θ2]
      · ring
      · intro w hw
        change 0 ≤ inner ℝ (w : E4) e0
        exact hw0 e0 hq1 _ (fun y hy => H1 y (flagFace_subset_flag x _ hy)) w hw
      · intro w hw
        change inner ℝ (w : E4) e0 ≤ 0
        have := hw0 (-e0) (by rw [inner_neg_right, hq1, neg_zero]) _
          (fun y hy => H2 y (flagFace_subset_flag x _ hy)) w hw
        rw [inner_neg_right] at this
        linarith
      · exact ((measure_mono fun w hw => mem_ball_zero_iff.2 hw.1).trans_lt
          measure_ball_lt_top).ne
      · exact ((measure_mono fun w hw => mem_ball_zero_iff.2 hw.1).trans_lt
          measure_ball_lt_top).ne
  · have hΓ1 : Γ = {e0} := by
      ext e
      simp only [mem_singleton_iff]
      constructor
      · intro he
        rcases apexDir_eq_or_neg hsites hX hc hk he0 (hΓ e he) with h | h
        · exact h
        · rw [h] at he
          exact absurd he hm
      · rintro rfl
        exact he0Γ
    subst hΓ1
    simp only [biUnion_singleton]
    rw [m1, mul_one, mul_one, mul_one]
    exact one e0 he0

end D4Packing.Voronoi
