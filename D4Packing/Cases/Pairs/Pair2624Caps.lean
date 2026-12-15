/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.EngineBridge
import D4Packing.Cases.Pairs.Pair2624Weights
import D4Packing.Cases.LemmaE2

/-!
# The slices of (26,24) with the caps (E.2)

The system for the slices of Table 4: the caps (E.2) of Lemma E.2 and the mark set with floors
`𝒰_{ℓ₀,ℓ}`; a certificate of a slice (`BentCert`), which excludes the numbers `u⁰_i` of Lemma E.2
(b) that meet the floors (`bent_excl`); and the slices whose marks start from the losses of `Γ`
(rows 11–13 of Table 4, through Lemma E.2 (c) (i) and (b), `slice_loss`).
-/

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

/-- The classes of (26,24): the 24 inner points (class 0) and the two outer points (class 1, indices
24, 25). -/
abbrev cls26 : Fin 26 → Fin 2 := cls2 (n := 26) 24

/-- The index of the first outer point, the paper's point 25. -/
def i24 : Fin 26 := ⟨24, by norm_num⟩
/-- The index of the second outer point, the paper's point 26. -/
def i25 : Fin 26 := ⟨25, by norm_num⟩

/-- The mark set `𝒰_{ℓ₀,ℓ} = {0 ≤ u_i ≤ ū_{r_i}, Σ u_i = 1, min{u₂₅, u₂₆} ≥ ℓ₀, max{u₂₅, u₂₆} ≥ ℓ}`
of the slices (the paper's points 25 and 26 are the indices 24 and 25). -/
def Ufl (h : Fin 2 → ℝ) (ℓ0 ℓ : ℝ) : Set (Fin 26 → ℝ) :=
  {u | ((∀ i, 0 ≤ u i ∧ u i ≤ h (cls26 i)) ∧ ∑ i, u i = 1) ∧ ℓ0 ≤ min (u i24) (u i25) ∧
    ℓ ≤ max (u i24) (u i25)}

/-- The caps (E.2): `β_rs(u, u') = b_rs + t − γ_rs (t − t_rs)₊` with `t = w_rs u + w_sr u'` and
`t_rs = max{w_rs ū_r, w_sr ū_s}`. -/
noncomputable def bentCap (h : Fin 2 → ℝ) (b w γ : Fin 2 → Fin 2 → ℝ) (r s : Fin 2)
    (u u' : ℝ) : ℝ :=
  bentRHS (b r s) (w r s * u + w s r * u') (γ r s) (tb h w r s)

/-- A certificate of a slice of Table 4 (windows `[a_r, v_r]`, steps `d_r`, floors `ℓ₀`, `ℓ`): its
`b_rs`, `w_rs`, `γ_rs`, `ū_r` satisfy (E.1) (`BentHyp`), `ū_r ≥ min{1, (v_r − a_r)/d_r}`, `ℓ ≤ ū₁`
and `Σ_r n_r ū_r ≥ 1`, and its data meet `MarkedConditions` for the system with classes `cls26`,
mark set `𝒰_{ℓ₀,ℓ}` and the caps (E.2). -/
def BentCert (a v d : Fin 2 → ℝ) (ℓ0 ℓ : ℝ) : Prop :=
  ∃ (b w γ : Fin 2 → Fin 2 → ℝ) (h : Fin 2 → ℝ), BentHyp a v d h b w γ ∧
    (∀ r, min 1 ((v r - a r) / d r) ≤ h r) ∧ ℓ ≤ h 1 ∧ 1 ≤ 24 * h 0 + 2 * h 1 ∧
    ∃ (Υ : (Fin 26 → E4) → (Fin 26 → ℝ) → ℝ) (c : ℝ) (P : List (D4Packing.Marked.PairRow (Fin 2)))
      (T : List (D4Packing.Marked.TripleRow (Fin 2))),
      D4Packing.Marked.MarkedConditions
          (⟨cls26, h, Ufl h ℓ0 ℓ, bentCap h b w γ⟩ : D4Packing.Marked.System (Fin 2) (Fin 26))
          Υ c P T

/-- A certificate of a slice excludes numbers `u⁰_i` as in Lemma E.2 (b) that meet the floors. -/
theorem bent_excl {a v d : Fin 2 → ℝ} {ℓ0 ℓ : ℝ} (C : BentCert a v d ℓ0 ℓ) (y : Fin 26 → E4)
    (hY : Classes y cls26 a v) (u0 : Fin 26 → ℝ)
    (hlo : ∀ i, (‖y i‖ - a (cls26 i)) / d (cls26 i) ≤ u0 i)
    (hhi : ∀ h : Fin 2 → ℝ, (∀ r, min 1 ((v r - a r) / d r) ≤ h r) → ℓ ≤ h 1 → ∀ i,
        u0 i ≤ h (cls26 i))
    (hsum : ∑ i, u0 i ≤ 1) (hf0 : ℓ0 ≤ min (u0 i24) (u0 i25))
        (hf : ℓ ≤ max (u0 i24) (u0 i25)) : False := by
  obtain ⟨b, w, γ, h, hB, hcap, hℓ, hn, Υ, c, P, T, hC⟩ := C
  have hU0 : U0 y cls26 a d h u0 := ⟨fun i => ⟨hlo i, hhi h hcap hℓ i⟩, hsum⟩
  have hn' : 1 ≤ ∑ r, (ncl cls26 r : ℝ) * h r := by
    rw [sum_ncl, sum_cls2 (by norm_num) h]; push_cast; linarith
  obtain ⟨⟨u, hu, hu1⟩, hall⟩ := lem_bent_b y cls26 a v d h b w γ hY hB hn' u0 hU0
  obtain ⟨-, hcapu⟩ := hall u hu hu1
  have hpos : ∀ i, 0 < ‖y i‖ := fun i => by linarith [hY.win_lo (cls26 i), hY.mem_lo i]
  refine D4Packing.Marked.marked_exclusion
      (⟨cls26, h, Ufl h ℓ0 ℓ, bentCap h b w γ⟩ : D4Packing.Marked.System (Fin 2) (Fin 26))
    (fun u hu => hu.1) Υ c P T hC
        ⟨fun i => dir (y i), u, fun i => D4Packing.Cases.norm_dir (hpos i), ?_,
        fun i j hij => hcapu i j hij⟩
  refine ⟨⟨fun i => ⟨?_, (hu i).2⟩, hu1⟩, ?_, ?_⟩
  · have h1 := hlo i
    have h2 : 0 ≤ (‖y i‖ - a (cls26 i)) / d (cls26 i) :=
      div_nonneg (by linarith [hY.mem_lo i]) (hB.d_pos _).le
    linarith [(hu i).1]
  · exact le_trans hf0 (min_le_min (hu i24).1 (hu i25).1)
  · exact le_trans hf (max_le_max (hu i24).1 (hu i25).1)

/-! ### The windows and steps of the slices -/

/-- The lower window ends `a = (2, 2.115)` of the slices. -/
noncomputable def aSl : Fin 2 → ℝ := f2 2 2.115
/-- The upper window ends `v = (2.11525, q₁)` of the slices. -/
noncomputable def vSl (q1 : ℝ) : Fin 2 → ℝ := f2 2.11525 q1
/-- The steps `d_r = (v_r − a_r)T/(Γ(a_r) − Γ(v_r))`, `T = 2Γ(2.115) + σ`, of Lemma E.2 (c) (i). -/
noncomputable def dSl (Γ : ℝ → ℝ) (σ q1 : ℝ) (r : Fin 2) : ℝ :=
  (vSl q1 r - aSl r) * (2 * Γ 2.115 + σ) / (Γ (aSl r) - Γ (vSl q1 r))

theorem cls26_lt {i : Fin 26} (h : i.val < 24) : cls26 i = 0 := by
  show (if i.val < 24 then (0 : Fin 2) else 1) = 0; rw [if_pos h]
theorem cls26_ge {i : Fin 26} (h : 24 ≤ i.val) : cls26 i = 1 := by
  show (if i.val < 24 then (0 : Fin 2) else 1) = 1; rw [if_neg (by omega)]
theorem cls26_24 : cls26 i24 = 1 := cls26_ge (by simp [i24])
theorem cls26_25 : cls26 i25 = 1 := cls26_ge (by simp [i25])

theorem classes26 (y : Fin 26 → E4) (hsep : Sep 2 y) (q1 : ℝ) (hq1 : 2.11525 ≤ q1)
    (hq1' : q1 ≤ 2.64)
    (hin : ∀ i : Fin 26, i.val < 24 → 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.11525)
    (hout : ∀ i : Fin 26, 24 ≤ i.val → 2.115 ≤ ‖y i‖ ∧ ‖y i‖ ≤ q1) : Classes y cls26 aSl (vSl q1) :=
  { sep := hsep
    win_lo := fun r => by unfold aSl f2; split <;> norm_num
    win_le := fun r => by unfold aSl vSl f2; split <;> linarith
    win_hi := fun r => by unfold vSl f2; split <;> linarith
    mem_lo := fun i => by
      by_cases h : i.val < 24
      · rw [cls26_lt h]; simp only [aSl, f2, ↓reduceIte]; exact (hin i h).1
      · rw [cls26_ge (by omega)]; simp only [aSl, f2, Fin.isValue, one_ne_zero, ↓reduceIte]
        exact (hout i (by omega)).1
    mem_hi := fun i => by
      by_cases h : i.val < 24
      · rw [cls26_lt h]; simp only [vSl, f2, ↓reduceIte]; exact (hin i h).2
      · rw [cls26_ge (by omega)]; simp only [vSl, f2, Fin.isValue, one_ne_zero, ↓reduceIte]
        exact (hout i (by omega)).2 }

theorem ratio_dSl (Γ : ℝ → ℝ) (σ q1 : ℝ) (r : Fin 2) (hT : 0 < 2 * Γ 2.115 + σ)
    (hva : aSl r < vSl q1 r) (hΓ : Γ (vSl q1 r) < Γ (aSl r)) :
    (vSl q1 r - aSl r) / dSl Γ σ q1 r = (Γ (aSl r) - Γ (vSl q1 r)) / (2 * Γ 2.115 + σ) := by
  unfold dSl
  have h1 : 0 < vSl q1 r - aSl r := by linarith
  have h2 : 0 < Γ (aSl r) - Γ (vSl q1 r) := by linarith
  field_simp

/-! ### Rows 11–13: marks from the losses of Γ -/

/-- The slices of Table 4 whose marks start from the losses of `Γ` (Lemma E.2 (c) (i) and (b)): for
`Γ` convex and nonincreasing on `[2, 2.64]` with `Γ(2) = 1`, `T = 2Γ(2.115) + σ`, floors
`ℓ₀ ≤ (Γ(2.115) − Γ(p₀))/T` and `ℓ ≤ (Γ(2.115) − Γ(q₀))/T`, and the certificate of the slice, inner
norms in `[2, 2.11525]`, outer norms in `[max{p₀, 2.115}, q₁]` and larger outer norm at least `q₀`
give `Σ Γ < 24 − σ`. -/
theorem slice_loss (Γ : ℝ → ℝ) (hΓc : ConvexOn ℝ (Set.Icc 2 2.64) Γ)
    (hΓa : AntitoneOn Γ (Set.Icc 2 2.64))
    (hΓ2 : Γ 2 = 1) (q0 q1 p0 ℓ0 ℓ σ : ℝ) (hσ : 0 ≤ σ) (hq1 : 2.11525 ≤ q1) (hq1' : q1 ≤ 2.64)
        (hp0 : 2 ≤ p0)
    (hq0 : 2 ≤ q0) (hΓv0 : Γ 2.11525 < 1) (hΓv1 : Γ q1 < Γ 2.115) (hT : 0 < 2 * Γ 2.115 + σ)
    (hf0 : ℓ0 ≤ (Γ 2.115 - Γ p0) / (2 * Γ 2.115 + σ))
        (hf1 : ℓ ≤ (Γ 2.115 - Γ q0) / (2 * Γ 2.115 + σ))
    (C : BentCert aSl (vSl q1) (dSl Γ σ q1) ℓ0 ℓ)
    (y : Fin 26 → E4) (hsep : Sep 2 y)
        (hin : ∀ i : Fin 26, i.val < 24 → 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.11525)
    (hout : ∀ i : Fin 26, 24 ≤ i.val → p0 ≤ ‖y i‖ ∧ 2.115 ≤ ‖y i‖ ∧ ‖y i‖ ≤ q1)
        (hq : q0 ≤ ‖y i25‖) :
    ∑ i, Γ ‖y i‖ < 24 - σ := by
  by_contra hc
  push Not at hc
  have hY := classes26 y hsep q1 hq1 hq1' hin (fun i hi => ⟨(hout i hi).2.1, (hout i hi).2.2⟩)
  have hTe : ∑ r, (ncl cls26 r : ℝ) * Γ (aSl r) - 24 + σ = 2 * Γ 2.115 + σ := by
    rw [sum_ncl, sum_cls2 (by norm_num) (fun r => Γ (aSl r))]
    simp only [aSl, f2, ↓reduceIte, Fin.isValue, one_ne_zero, hΓ2]; push_cast; ring
  have hΓr : ∀ r, Γ (vSl q1 r) < Γ (aSl r) := fun r => by
    unfold vSl aSl f2; split
    · rw [hΓ2]; exact hΓv0
    · exact hΓv1
  have hva : ∀ r, aSl r < vSl q1 r := fun r => by unfold aSl vSl f2; split <;> linarith
  have hd : ∀ r, dSl Γ σ q1 r = (vSl q1 r - aSl r) * (∑ r, (ncl cls26 r : ℝ) * Γ (aSl r) - 24 + σ) /
      (Γ (aSl r) - Γ (vSl q1 r)) := fun r => by rw [hTe]; rfl
  have key := fun (h : Fin 2 → ℝ)
      (hh : ∀ r, min 1 ((Γ (aSl r) - Γ (vSl q1 r)) /
          (∑ r, (ncl cls26 r : ℝ) * Γ (aSl r) - 24 + σ)) ≤ h r) =>
    lem_bent_c_i y cls26 aSl (vSl q1) (dSl Γ σ q1) h hY Γ hΓc hΓa hΓr σ hσ
        (by rw [hTe]; exact hT) hd hh
      (by linarith)
  obtain ⟨⟨hU1, hU2⟩, hp⟩ := key (fun _ => 1) (fun r => min_le_left _ _)
  simp only [hTe] at hU1 hU2 hp
  refine bent_excl C y hY (fun i => (Γ (aSl (cls26 i)) - Γ ‖y i‖) / (2 * Γ 2.115 + σ))
    (fun i => (hU1 i).1) (fun h hcap hℓ i => ?_) hU2 ?_ ?_
  · obtain ⟨⟨hV, -⟩, -⟩ := key h
      (fun r => by rw [hTe, ← ratio_dSl Γ σ q1 r hT (hva r) (hΓr r)]; exact hcap r)
    simp only [hTe] at hV
    exact (hV i).2
  · have h24 := hp i24 p0 hp0 (hout i24 (by simp [i24])).1
    have h25 := hp i25 p0 hp0 (hout i25 (by simp [i25])).1
    simp only [cls26_24, cls26_25, aSl, f2, Fin.isValue, one_ne_zero, ↓reduceIte] at h24 h25 ⊢
    exact le_min (le_trans hf0 h24) (le_trans hf0 h25)
  · have h25 := hp i25 q0 hq0 hq
    simp only [cls26_25, aSl, f2, Fin.isValue, one_ne_zero, ↓reduceIte] at h25 ⊢
    exact le_trans (le_trans hf1 h25) (le_max_right _ _)

end D4Packing.CasePairs
