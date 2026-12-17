/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Marked.Defs

/-!
# Lemma 4.2: marks and caps

Lemma 4.2 (`lem_chord`) for any finite set of points sorted into any classes with any windows, and
the sentence after it in Section 4.3: the directions and marks of a configuration with
`Σ_i K₁(s_i) ≥ 24 − σ` solve (𝒮) with the caps (4.2) (`heavy_solves`). Here `κ` is
`D4Packing.TwoClassCount.kap`, and the mark bounds `ū_r` of the paper are `h r`.
-/

namespace D4Packing.Marked

open Finset D4Packing.PackingBounds D4Packing.TwoClassCount
open scoped Classical

variable {C ι : Type} [Fintype C] [Fintype ι]

/-- The data of Section 4.2: the class `r_i` of each point, the windows `[a_r, v_r]`, the mark
bounds `ū_r` (`h r`) and `σ`. -/
structure Windows (C ι : Type) where
  cls : ι → C
  a : C → ℝ
  v : C → ℝ
  h : C → ℝ
  σ : ℝ

namespace Windows

/-- `n_r`, the number of points of class `r`. -/
noncomputable def n (W : Windows C ι) (r : C) : ℕ := (univ.filter fun i => W.cls i = r).card

/-- `T = Σ_r n_r K₁(a_r) − 24 + σ`. -/
noncomputable def T (W : Windows C ι) : ℝ := ∑ r, (W.n r : ℝ) * K1 (W.a r) - 24 + W.σ

/-- `A_r = (K₁(a_r) − K₁(v_r))/T`. -/
noncomputable def A (W : Windows C ι) (r : C) : ℝ := (K1 (W.a r) - K1 (W.v r)) / W.T

/-- `d_r = (v_r − a_r)/A_r` (which is `0` when `a_r = v_r`, as division by zero gives zero). -/
noncomputable def d (W : Windows C ι) (r : C) : ℝ := (W.v r - W.a r) / W.A r

/-- `w_rs = d_r/(2a_s) · (1 + (4 − a_s²)/(a_r v_r))`. -/
noncomputable def w (W : Windows C ι) (r s : C) : ℝ :=
  W.d r / (2 * W.a s) * (1 + (4 - W.a s ^ 2) / (W.a r * W.v r))

/-- The cap `min{κ(v_r, v_s), κ(a_r, a_s) + w_rs u + w_sr v, 1 − 2/2.64²}` of (4.2), with
`κ(y, z) = (y² + z² − 4)/(2yz)` as in (4.1). -/
noncomputable def cap (W : Windows C ι) (r s : C) (u v : ℝ) : ℝ :=
  min (kap (W.v r) (W.v s)) (min (kap (W.a r) (W.a s) + W.w r s * u + W.w s r * v)
      (1 - 2 / 2.64 ^ 2))

/-- The system (𝒮) with the caps (4.2) and `𝒰 = {0 ≤ u_i ≤ ū_{r_i}, Σ u_i = 1}`. -/
noncomputable def system (W : Windows C ι) : System C ι where
  cls := W.cls
  h := W.h
  U := {u | (∀ i, 0 ≤ u i ∧ u i ≤ W.h (W.cls i)) ∧ ∑ i, u i = 1}
  β := W.cap

theorem sum_n (W : Windows C ι) (f : C → ℝ) : ∑ r, (W.n r : ℝ) * f r = ∑ i, f (W.cls i) := by
  rw [← Finset.sum_fiberwise (s := (univ : Finset ι)) (g := W.cls) (f := fun i => f (W.cls i))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_congr rfl (fun i hi => by
      rw [(Finset.mem_filter.1 hi).2] : ∀ i ∈ univ.filter (fun i => W.cls i = r),
    f (W.cls i) = f r)]
  simp [n]

end Windows

/-- `κ` increases in its first variable on `[2, ∞) × [2, 2.64]`. -/
theorem kap_mono_left {a y z : ℝ} (ha : 2 ≤ a) (hay : a ≤ y) (hz2 : 2 ≤ z) (hz : z ≤ 2.64) :
    kap a z ≤ kap y z := by
  have ha0 : 0 < a := by linarith
  have hy0 : 0 < y := by linarith
  have hz0 : 0 < z := by linarith
  have e := kap_sub a y z ha0.ne' hy0.ne' hz0.ne'
  have hb : 0 ≤ 1 + (4 - z ^ 2) / (a * y) := by
    have hay' : 0 < a * y := mul_pos ha0 hy0
    have : 1 + (4 - z ^ 2) / (a * y) = (a * y + 4 - z ^ 2) / (a * y) := by field_simp; ring
    rw [this]
    apply div_nonneg _ hay'.le
    nlinarith
  have : 0 ≤ (y - a) / (2 * z) * (1 + (4 - z ^ 2) / (a * y)) :=
    mul_nonneg (div_nonneg (by linarith) (by linarith)) hb
  linarith

theorem kap_mono {a b y z : ℝ} (ha : 2 ≤ a) (hay : a ≤ y) (hy : y ≤ 2.64) (hb : 2 ≤ b) (hbz : b ≤ z)
    (hz : z ≤ 2.64) : kap a b ≤ kap y z := by
  have h1 : kap a b ≤ kap y b := kap_mono_left ha hay hb (by linarith)
  have h2 : kap b y ≤ kap z y := kap_mono_left hb hbz (by linarith) hy
  have e1 := kap_symm y b
  have e2 := kap_symm y z
  linarith

theorem kap_top : kap 2.64 2.64 = 1 - 2 / 2.64 ^ 2 := by
  unfold kap; norm_num

/-- **Lemma 4.2.** If `Σ_i K₁(s_i) ≥ 24 − σ` and `Σ_r n_r ū_r ≥ 1`, there are numbers `u_i` with
`0 ≤ u_i ≤ ū_{r_i}` and `Σ_i u_i = 1` such that for all `i`, and for all `i ≠ j`, with `r = r_i` and
`s = r_j`, `s_i ≤ a_r + d_r u_i` and
`x_ij ≤ min{κ(v_r, v_s), κ(a_r, a_s) + w_rs u_i + w_sr u_j, 1 − 2/2.64²}` (4.2). (The setting of
Section 4.2 is in the hypotheses: points `y_i` of `ℝ⁴` with `|y_i − y_j| ≥ 2` and norms
`s_i = |y_i|` in the windows `[a_r, v_r] ⊂ [2, 2.64]`, `K₁(a_r) > K₁(v_r)` or `a_r = v_r`, `σ ≥ 0`,
`T > 0` and `ū_r ∈ [min{1, A_r}, 1]`; `x_ij = ⟨y_i/s_i, y_j/s_j⟩`.) -/
theorem lem_chord (W : Windows C ι) (y : ι → E4)
    (hsep : ∀ i j, i ≠ j → 2 ≤ ‖y i - y j‖)
    (hwin : ∀ r, 2 ≤ W.a r ∧ W.a r ≤ W.v r ∧ W.v r ≤ 2.64)
    (hin : ∀ i, W.a (W.cls i) ≤ ‖y i‖ ∧ ‖y i‖ ≤ W.v (W.cls i))
    (hK : ∀ r, K1 (W.v r) < K1 (W.a r) ∨ W.a r = W.v r)
    (_hσ : 0 ≤ W.σ) (hT : 0 < W.T)
    (hh : ∀ r, min 1 (W.A r) ≤ W.h r ∧ W.h r ≤ 1)
    (heavy : 24 - W.σ ≤ ∑ i, K1 ‖y i‖) (hsum : 1 ≤ ∑ r, (W.n r : ℝ) * W.h r) :
    ∃ u : ι → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ W.h (W.cls i)) ∧ ∑ i, u i = 1 ∧
      (∀ i, ‖y i‖ ≤ W.a (W.cls i) + W.d (W.cls i) * u i) ∧
      ∀ i j, i ≠ j → inner ℝ ((‖y i‖)⁻¹ • y i) ((‖y j‖)⁻¹ • y j) ≤
          W.cap (W.cls i) (W.cls j) (u i) (u j) := by
  set s : ι → ℝ := fun i => ‖y i‖ with hs_def
  set Tc := W.T with hTc
  have hA2 : ∀ r, 2 ≤ W.a r := fun r => (hwin r).1
  have hAV : ∀ r, W.a r ≤ W.v r := fun r => (hwin r).2.1
  have hV : ∀ r, W.v r ≤ 2.64 := fun r => (hwin r).2.2
  have hs2 : ∀ i, 2 ≤ s i := fun i => le_trans (hA2 _) (hin i).1
  have hs0 : ∀ i, 0 < s i := fun i => by linarith [hs2 i]
  -- the losses `e_i = K₁(a_{r_i}) − K₁(s_i)`
  set e : ι → ℝ := fun i => K1 (W.a (W.cls i)) - K1 (s i) with he_def
  have he0 : ∀ i, 0 ≤ e i := by
    intro i
    have := K1_antitoneOn (Set.mem_Ici.2 (hA2 (W.cls i))) (Set.mem_Ici.2 (hs2 i)) (hin i).1
    simp only [he_def]; linarith
  have hAdef : ∀ r, K1 (W.a r) - K1 (W.v r) = W.A r * Tc := by
    intro r; simp only [Windows.A]; rw [div_mul_cancel₀ _ hT.ne']
  have hA0 : ∀ r, 0 ≤ W.A r := by
    intro r
    have := K1_antitoneOn (Set.mem_Ici.2 (hA2 r)) (Set.mem_Ici.2 (le_trans (hA2 r) (hAV r))) (hAV r)
    exact div_nonneg (by linarith) hT.le
  have heA : ∀ i, e i ≤ W.A (W.cls i) * Tc := by
    intro i
    have := K1_antitoneOn (Set.mem_Ici.2 (hs2 i))
      (Set.mem_Ici.2 (le_trans (hA2 _) (hAV (W.cls i)))) (hin i).2
    rw [← hAdef]; simp only [he_def]; linarith
  have hd0 : ∀ r, 0 ≤ W.d r := fun r => div_nonneg (by linarith [hAV r]) (hA0 r)
  -- the chord: `s_i − a_r ≤ d_r e_i/T`
  have hchord : ∀ i, s i - W.a (W.cls i) ≤ W.d (W.cls i) * (e i / Tc) := by
    intro i
    rcases hK (W.cls i) with hlt | heq
    · have hav : W.a (W.cls i) < W.v (W.cls i) := by
        rcases (hAV (W.cls i)).lt_or_eq with h | h
        · exact h
        · rw [h] at hlt; exact absurd hlt (lt_irrefl _)
      have hc := chord_le K1_convexOn (hA2 (W.cls i)) hav (hin i).1 (hin i).2
      have hAr : 0 < W.A (W.cls i) := div_pos (by linarith) hT
      have hva : 0 < W.v (W.cls i) - W.a (W.cls i) := by linarith
      have hAd := hAdef (W.cls i)
      have hprod : (K1 (W.v (W.cls i)) - K1 (W.a (W.cls i)))
            * ((s i - W.a (W.cls i)) / (W.v (W.cls i) - W.a (W.cls i)))
          = -(W.A (W.cls i) * Tc * ((s i - W.a (W.cls i)) / (W.v (W.cls i) - W.a (W.cls i)))) := by
        rw [show K1 (W.v (W.cls i)) - K1 (W.a (W.cls i)) = -(W.A (W.cls i) * Tc) by linarith]; ring
      have hge : W.A (W.cls i) * Tc * ((s i - W.a (W.cls i)) / (W.v (W.cls i) - W.a (W.cls i))) ≤
          e i := by
        simp only [he_def]; linarith
      have key : W.d (W.cls i) * (e i / Tc) - (s i - W.a (W.cls i))
          = (W.v (W.cls i) - W.a (W.cls i)) / (W.A (W.cls i) * Tc)
            * (e i - W.A (W.cls i) * Tc *
                ((s i - W.a (W.cls i)) / (W.v (W.cls i) - W.a (W.cls i)))) := by
        simp only [Windows.d]; field_simp
      have : 0 ≤ W.d (W.cls i) * (e i / Tc) - (s i - W.a (W.cls i)) := by
        rw [key]; exact mul_nonneg (div_nonneg hva.le (mul_pos hAr hT).le) (by linarith)
      linarith
    · have h1 : s i = W.a (W.cls i) := le_antisymm (by rw [heq]; exact (hin i).2) (hin i).1
      have h2 : 0 ≤ W.d (W.cls i) * (e i / Tc) := mul_nonneg (hd0 _) (div_nonneg (he0 i) hT.le)
      linarith
  -- the sum of the losses is at most T
  have hE : ∑ i, e i ≤ Tc := by
    simp only [he_def, Finset.sum_sub_distrib]
    have hTT : Tc = ∑ i, K1 (W.a (W.cls i)) - 24 + W.σ := by
      rw [hTc, Windows.T, W.sum_n (fun r => K1 (W.a r))]
    have h24 : 24 - W.σ ≤ ∑ i, K1 (s i) := heavy
    linarith
  have hE0 : 0 ≤ ∑ i, e i := Finset.sum_nonneg (fun i _ => he0 i)
  -- `e_i/T ≤ ū_r`
  have heh : ∀ i, e i / Tc ≤ W.h (W.cls i) := by
    intro i
    have hei : e i ≤ ∑ j, e j := Finset.single_le_sum (fun j _ => he0 j) (Finset.mem_univ i)
    have h1 : e i / Tc ≤ 1 := by rw [div_le_one hT]; linarith
    have h2 : e i / Tc ≤ W.A (W.cls i) := by rw [div_le_iff₀ hT]; exact heA i
    exact le_trans (le_min h1 h2) (hh (W.cls i)).1
  -- raise the numbers `e_i/T` within `[e_i/T, ū_{r_i}]` until they add up to `1`
  set H : ℝ := ∑ i, W.h (W.cls i) with hH_def
  have hH1 : 1 ≤ H := by rw [hH_def, ← W.sum_n W.h]; exact hsum
  set E : ℝ := (∑ i, e i) / Tc with hE_def
  have hE1 : E ≤ 1 := by rw [hE_def, div_le_one hT]; exact hE
  have hEH : E ≤ H := le_trans hE1 hH1
  set lam : ℝ := if H - E = 0 then 0 else (1 - E) / (H - E) with hlam
  set u : ι → ℝ := fun i => e i / Tc + lam * (W.h (W.cls i) - e i / Tc) with hu_def
  have hlam0 : 0 ≤ lam := by
    rw [hlam]; split_ifs with h
    · exact le_rfl
    · exact div_nonneg (by linarith) (by linarith)
  have hlam1 : lam ≤ 1 := by
    rw [hlam]; split_ifs with h
    · norm_num
    · rw [div_le_one (lt_of_le_of_ne (by linarith) (Ne.symm h))]; linarith
  have hsumu : ∑ i, u i = 1 := by
    simp only [hu_def, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        ← Finset.sum_div]
    rw [← hH_def, ← hE_def]
    rw [hlam]; split_ifs with h
    · have : E = H := by linarith
      have : E = 1 := le_antisymm hE1 (this ▸ hH1)
      simp [this]
    · field_simp; ring
  have hu0 : ∀ i, e i / Tc ≤ u i := by
    intro i; simp only [hu_def]
    have := heh i; nlinarith
  have huh : ∀ i, u i ≤ W.h (W.cls i) := by
    intro i; simp only [hu_def]
    have := heh i; nlinarith
  have hunn : ∀ i, 0 ≤ u i := fun i => le_trans (div_nonneg (he0 i) hT.le) (hu0 i)
  have hsd : ∀ i, s i - W.a (W.cls i) ≤ W.d (W.cls i) * u i := fun i =>
    le_trans (hchord i) (mul_le_mul_of_nonneg_left (hu0 i) (hd0 _))
  refine ⟨u, fun i => ⟨hunn i, huh i⟩, hsumu, fun i => by linarith [hsd i], ?_⟩
  -- the caps
  intro i j hij
  have hd : 2 ≤ ‖y i - y j‖ := hsep i j hij
  have hsq : ‖y i - y j‖ ^ 2 = s i ^ 2 + s j ^ 2 - 2 * inner ℝ (y i) (y j) := by
    rw [@norm_sub_sq_real]; simp only [hs_def]; ring
  have hinn : inner ℝ ((s i)⁻¹ • y i) ((s j)⁻¹ • y j) = inner ℝ (y i) (y j) / (s i * s j) := by
    simp only [real_inner_smul_left, real_inner_smul_right]
    have := (hs0 i).ne'
    have := (hs0 j).ne'
    field_simp
  have hk : inner ℝ ((s i)⁻¹ • y i) ((s j)⁻¹ • y j) ≤ kap (s i) (s j) := by
    rw [hinn, kap, div_le_div_iff₀ (mul_pos (hs0 i) (hs0 j))
      (by have := hs0 i; have := hs0 j; nlinarith)]
    have h4 : 4 ≤ ‖y i - y j‖ ^ 2 := by nlinarith
    have h2 : 2 * inner ℝ (y i) (y j) ≤ s i ^ 2 + s j ^ 2 - 4 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h2 (mul_pos (hs0 i) (hs0 j)).le]
  -- the caps `κ(v_r, v_s)` and `1 − 2/2.64²`
  have hceil : kap (s i) (s j) ≤ kap (W.v (W.cls i)) (W.v (W.cls j)) :=
    kap_mono (hs2 i) (hin i).2 (hV _) (hs2 j) (hin j).2 (hV _)
  have htop : kap (W.v (W.cls i)) (W.v (W.cls j)) ≤ 1 - 2 / 2.64 ^ 2 := by
    rw [← kap_top]
    exact kap_mono (le_trans (hA2 _) (hAV _)) (hV _) le_rfl (le_trans (hA2 _) (hAV _)) (hV _) le_rfl
  -- the affine cap
  have hp : ∀ r t : C, 0 ≤ 1 + (4 - W.a t ^ 2) / (W.a r * W.v r) := by
    intro r t
    have h1 : 0 < W.a r * W.v r := mul_pos (by linarith [hA2 r]) (by linarith [hA2 r, hAV r])
    have h3 : W.a t ≤ 2.64 := le_trans (hAV t) (hV t)
    have h4 : 4 ≤ W.a r * W.v r := by nlinarith [hA2 r, hAV r]
    have h5 : -1 ≤ (4 - W.a t ^ 2) / (W.a r * W.v r) := by
      rw [le_div_iff₀ h1]; nlinarith [hA2 t]
    linarith
  have hkl := kap_le (hA2 (W.cls i)) (hA2 (W.cls j)) (hin i).1 (hin i).2 (hin j).1 (hin j).2
    (hp (W.cls i) (W.cls j)) (hp (W.cls j) (W.cls i))
  have hq : ∀ r t : C, 0 ≤ (1 + (4 - W.a t ^ 2) / (W.a r * W.v r)) / (2 * W.a t) :=
    fun r t => div_nonneg (hp r t) (by linarith [hA2 t])
  have t1 : ∀ i j : ι, (s i - W.a (W.cls i))
      * ((1 + (4 - W.a (W.cls j) ^ 2) / (W.a (W.cls i) * W.v (W.cls i))) / (2 * W.a (W.cls j)))
      ≤ W.w (W.cls i) (W.cls j) * u i := by
    intro i j
    calc (s i - W.a (W.cls i))
          * ((1 + (4 - W.a (W.cls j) ^ 2) / (W.a (W.cls i) * W.v (W.cls i))) / (2 * W.a (W.cls j)))
        ≤ W.d (W.cls i) * u i
          * ((1 + (4 - W.a (W.cls j) ^ 2) / (W.a (W.cls i) * W.v (W.cls i))) /
              (2 * W.a (W.cls j))) :=
          mul_le_mul_of_nonneg_right (hsd i) (hq _ _)
      _ = W.w (W.cls i) (W.cls j) * u i := by simp only [Windows.w]; ring
  have haff : kap (s i) (s j) ≤ kap (W.a (W.cls i)) (W.a (W.cls j)) + W.w (W.cls i) (W.cls j) * u i
      + W.w (W.cls j) (W.cls i) * u j := by
    linarith [t1 i j, t1 j i]
  simp only [Windows.cap]
  exact le_min (le_trans hk hceil) (le_min (le_trans hk haff) (le_trans hk (le_trans hceil htop)))

/-- The sentence after Lemma 4.2 in Section 4.3: when `Σ_r n_r ū_r ≥ 1`, the directions and marks of
a configuration with `Σ_i K₁(s_i) ≥ 24 − σ` solve (𝒮) with the caps (4.2) and
`𝒰 = {0 ≤ u_i ≤ ū_{r_i}, Σ u_i = 1}`. -/
theorem heavy_solves (W : Windows C ι) (y : ι → E4)
    (hsep : ∀ i j, i ≠ j → 2 ≤ ‖y i - y j‖)
    (hwin : ∀ r, 2 ≤ W.a r ∧ W.a r ≤ W.v r ∧ W.v r ≤ 2.64)
    (hin : ∀ i, W.a (W.cls i) ≤ ‖y i‖ ∧ ‖y i‖ ≤ W.v (W.cls i))
    (hK : ∀ r, K1 (W.v r) < K1 (W.a r) ∨ W.a r = W.v r)
    (hσ : 0 ≤ W.σ) (hT : 0 < W.T)
    (hh : ∀ r, min 1 (W.A r) ≤ W.h r ∧ W.h r ≤ 1)
    (heavy : 24 - W.σ ≤ ∑ i, K1 ‖y i‖) (hsum : 1 ≤ ∑ r, (W.n r : ℝ) * W.h r) :
    ∃ u : ι → ℝ, W.system.Sol (fun i => (‖y i‖)⁻¹ • y i) u := by
  obtain ⟨u, hu, hs, _, hc⟩ := lem_chord W y hsep hwin hin hK hσ hT hh heavy hsum
  refine ⟨u, fun i => ?_, ⟨hu, hs⟩, hc⟩
  have h0 : 0 < ‖y i‖ := by linarith [(hwin (W.cls i)).1, (hin i).1]
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']

end D4Packing.Marked
