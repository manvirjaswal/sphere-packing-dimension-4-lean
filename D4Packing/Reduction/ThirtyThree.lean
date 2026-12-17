/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Reduction.Mixed

/-!
# Proposition 3.8

Proposition 3.8 (`prop_33_of`, `prop_33`) from its certificate, as proved in Appendix B: points `y`
with `|y| = 2h` are halved (`Config.of_finset_half`), the two-point form with `e = μe₁` gives
`Σ_i K₁(2h_i) ≤ cμ² + Σ_i B_μ(τ_i)`, `τ_i = h_i − 1` (`radial33`), and the case `(25, 1.021)` of
Proposition 3.7 (a) shows that `25` or more inner points have `Σ_inner τ_i > 0.021`.
-/

namespace D4Packing.Reduction

open Real Finset D4Packing.PackingBounds

/-- Points with norms in `[2, 2R]` and mutual distances at least `2`, halved, form a configuration
with norms `|y|/2` in `[1, R]`. -/
theorem Config.of_finset_half (Y : Finset E4) (R : ℝ) (hY : ∀ y ∈ Y, 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * R)
    (hsep : SepSet 2 Y) :
    Config (ι := Y) R (fun i => ‖(i : E4)‖ / 2) (fun i => (‖(i : E4)‖)⁻¹ • (i : E4)) := by
  refine ⟨fun i => ?_, fun i => by linarith [(hY i i.2).1], fun i => by linarith [(hY i i.2).2],
    fun i j hij => ?_⟩
  · have h1 := (hY i i.2).1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by positivity)]
  · have hi := (hY i i.2).1
    have hj := (hY j j.2).1
    have hd := hsep i i.2 j j.2 (fun hh => hij (Subtype.ext hh))
    rw [dist_eq_norm] at hd
    have hsq : (4 : ℝ) ≤ ‖(i : E4) - (j : E4)‖ ^ 2 := by nlinarith
    rw [norm_sub_sq_real] at hsq
    have hin : 2 * (‖(i : E4)‖ / 2) * (‖(j : E4)‖ / 2)
        * inner ℝ ((‖(i : E4)‖)⁻¹ • (i : E4)) ((‖(j : E4)‖)⁻¹ • (j : E4))
        = inner ℝ (i : E4) (j : E4) / 2 := by
      rw [real_inner_smul_left, real_inner_smul_right]
      field_simp
    rw [hin]
    nlinarith

/-- The two-point form of the proof of Proposition 3.8, with `e = μe₁` and the terms with `i ≠ j`
dropped, as `𝒦 ≤ 0` there: `0 ≤ cμ² + Σ_i (2μbᵗv(a_i) + 𝒦(a_i, a_i, 1))`. -/
theorem radial33 (hposA : PosAHyp) (X : RadialData) (hX : X.PSD)
    (hK : ∀ h k t, 1 ≤ h → h ≤ 1.3 → 1 ≤ k → k ≤ 1.3 → -1 ≤ t →
      t ≤ (1 + (h ^ 2 - 1) + (k ^ 2 - 1)) / (2 * h * k) → X.K (h ^ 2 - 1) (k ^ 2 - 1) t ≤ 0)
    {ι : Type} [Fintype ι] (h : ι → ℝ) (x : ι → E4) (cfg : Config 1.3 h x) (μ : ℝ) :
    0 ≤ X.c * μ ^ 2 + ∑ i, (2 * μ * X.bv (h i ^ 2 - 1) + X.K (h i ^ 2 - 1) (h i ^ 2 - 1) 1) := by
  classical
  have rf := radial_form hposA X hX h x cfg.unit cfg.pos μ
  rw [sum_sum_eq_diag_add_offd] at rf
  have hdiag : ∀ i, X.K (h i ^ 2 - 1) (h i ^ 2 - 1) (inner ℝ (x i) (x i))
      = X.K (h i ^ 2 - 1) (h i ^ 2 - 1) 1 := fun i => by rw [inner_self_unit (cfg.unit i)]
  simp only [hdiag] at rf
  have hoff : offd (fun i j => X.K (h i ^ 2 - 1) (h j ^ 2 - 1) (inner ℝ (x i) (x j)))
      ≤ offd (fun (_ _ : ι) => (0 : ℝ)) :=
    offd_mono fun i j hij => hK _ _ _ (cfg.lo i) (cfg.hi i) (cfg.lo j) (cfg.hi j)
      (inner_ge_neg_one (cfg.unit i) (cfg.unit j)) (cfg.cos_le hij)
  have hz : offd (fun (_ _ : ι) => (0 : ℝ)) = 0 := by simp [offd]
  rw [hz] at hoff
  have e : ∑ i, (2 * μ * X.bv (h i ^ 2 - 1) + X.K (h i ^ 2 - 1) (h i ^ 2 - 1) 1)
      = 2 * μ * ∑ i, X.bv (h i ^ 2 - 1) + ∑ i, X.K (h i ^ 2 - 1) (h i ^ 2 - 1) 1 := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  rw [e]
  linarith

theorem g_lower {h : ℝ} (_h1 : 1 ≤ h) (h2 : h ≤ 1.32) : 1 - 25 * (h - 1) / 4 ≤ g h := by
  rw [g_eq h2]
  nlinarith [sq_nonneg (25 * (h - 1) / 8)]

/-- **Proposition 3.8.** Let `Y` be a set of `n ≥ 33` points of `ℝ⁴` with norms in `[2, 2.572730]`
and mutual distances at least `2`. Then `Σ_y K₁(|y|) < 23.996`. The paper states
`Σ_y K₁(|y|) < 24`; this theorem proves the stronger bound. (The statement is `Prop33`; proved
from the certificate `ThirtyThreeCheck` and the case `(25, 1.021)` of Proposition 3.7 (a), with
Lemma 4.1 (a) taken as a hypothesis.) -/
theorem prop_33_of (hposA : PosAHyp)
    (hb25 : ∀ Z : Finset E4, Z.card = 25 → (∀ z ∈ Z, 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 1.021) → SepSet 1 Z →
      ∑ z ∈ Z, g ‖z‖ < 24)
    (hchk : ThirtyThreeCheck) : Prop33 := by
  classical
  intro Y hcard hY hsep
  obtain ⟨X, hX, hc, hK, hB⟩ := hchk
  have cfg : Config (ι := Y) 1.3 (fun i => ‖(i : E4)‖ / 2) (fun i => (‖(i : E4)‖)⁻¹ • (i : E4)) :=
    (Config.of_finset_half Y 1.286365
      (fun y hy => ⟨(hY y hy).1, by have := (hY y hy).2; linarith⟩) hsep).mono (by norm_num)
  -- `Σ K₁ ≤ cμ² + Σ_i B_μ(τ_i)`, with the bounds on `B_μ` for inner and outer points
  have key : ∀ μ α lam β : ℝ,
      (μ, α, lam, β) ∈ ([(1, -0.387246, 0, -0.423031), (41 / 40, -0.456650, 0.75, -0.443919)] :
        List (ℝ × ℝ × ℝ × ℝ)) →
      ∑ y ∈ Y, K1 ‖y‖
        ≤ X.c * μ ^ 2 + ∑ y ∈ Y, (if ‖y‖ / 2 ≤ r_w then α - lam * (‖y‖ / 2 - 1) else β) := by
    intro μ α lam β hp
    have hBp := hB (μ, α, lam, β) hp
    dsimp only at hBp
    have rf := radial33 hposA X hX hK _ _ cfg μ
    have hpt : ∀ i : Y, K1 ‖(i : E4)‖ + (2 * μ * X.bv ((‖(i : E4)‖ / 2) ^ 2 - 1)
          + X.K ((‖(i : E4)‖ / 2) ^ 2 - 1) ((‖(i : E4)‖ / 2) ^ 2 - 1) 1)
        ≤ (if ‖(i : E4)‖ / 2 ≤ r_w then α - lam * (‖(i : E4)‖ / 2 - 1) else β) := by
      intro i
      have h1 : (1 : ℝ) ≤ ‖(i : E4)‖ / 2 := by linarith [(hY i i.2).1]
      have h2 : ‖(i : E4)‖ / 2 ≤ 1.286365 := by linarith [(hY i i.2).2]
      have h3 := hBp (‖(i : E4)‖ / 2) h1 h2
      have e2 : 2 * (‖(i : E4)‖ / 2) = ‖(i : E4)‖ := by ring
      rw [e2] at h3
      split_ifs with hi
      · linarith [h3.1 hi]
      · linarith [h3.2 (not_le.mp hi)]
    have hs := Finset.sum_le_sum (fun i (_ : i ∈ (univ : Finset Y)) => hpt i)
    rw [Finset.sum_add_distrib, Finset.sum_coe_sort Y (fun y => K1 ‖y‖),
      Finset.sum_coe_sort Y (fun y => if ‖y‖ / 2 ≤ r_w then α - lam * (‖y‖ / 2 - 1) else β)] at hs
    linarith
  have hsum : ∀ α lam β : ℝ,
      ∑ y ∈ Y, (if ‖y‖ / 2 ≤ r_w then α - lam * (‖y‖ / 2 - 1) else β)
        = ((Y.filter (fun y => ‖y‖ / 2 ≤ r_w)).card : ℝ) * α
          - lam * ∑ y ∈ Y.filter (fun y => ‖y‖ / 2 ≤ r_w), (‖y‖ / 2 - 1)
          + ((Y.filter (fun y => ¬‖y‖ / 2 ≤ r_w)).card : ℝ) * β := by
    intro α lam β
    simp only [Finset.sum_ite, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
  have hNM : ((Y.filter (fun y => ‖y‖ / 2 ≤ r_w)).card : ℝ)
      + ((Y.filter (fun y => ¬‖y‖ / 2 ≤ r_w)).card : ℝ) = Y.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := Y) (fun y => ‖y‖ / 2 ≤ r_w)
  have hn : (33 : ℝ) ≤ Y.card := by exact_mod_cast hcard
  have hM0 : (0 : ℝ) ≤ ((Y.filter (fun y => ¬‖y‖ / 2 ≤ r_w)).card : ℝ) := Nat.cast_nonneg _
  have hτ0 : ∀ y ∈ Y, 0 ≤ ‖y‖ / 2 - 1 := fun y hy => by linarith [(hY y hy).1]
  by_cases hN : (Y.filter (fun y => ‖y‖ / 2 ≤ r_w)).card ≤ 24
  · -- at most 24 inner points
    have k1 := key 1 (-0.387246) 0 (-0.423031) (by simp)
    rw [hsum] at k1
    have hN' : ((Y.filter (fun y => ‖y‖ / 2 ≤ r_w)).card : ℝ) ≤ 24 := by exact_mod_cast hN
    linarith
  · -- at least 25 inner points: by Proposition 3.7 (a), `Σ_inner τ_i > 0.021`
    push Not at hN
    have hN25 : 25 ≤ (Y.filter (fun y => ‖y‖ / 2 ≤ r_w)).card := hN
    have hTin : 0.021 < ∑ y ∈ Y.filter (fun y => ‖y‖ / 2 ≤ r_w), (‖y‖ / 2 - 1) := by
      by_contra hcon
      push Not at hcon
      obtain ⟨W, hW, hWc⟩ := Finset.exists_subset_card_eq hN25
      have hWY : ∀ y ∈ W, y ∈ Y := fun y hy => Finset.mem_of_mem_filter y (hW hy)
      have hWsum : ∑ y ∈ W, (‖y‖ / 2 - 1) ≤ 0.021 :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg hW
          (fun y hy _ => hτ0 y (Finset.mem_of_mem_filter y hy))) hcon
      have hτW : ∀ y ∈ W, ‖y‖ / 2 - 1 ≤ 0.021 := fun y hy =>
        le_trans (Finset.single_le_sum (f := fun y => ‖y‖ / 2 - 1)
            (fun z hz => hτ0 z (hWY z hz)) hy) hWsum
      set φ : E4 → E4 := fun y => (1 / 2 : ℝ) • y with hφ
      have hinj : Function.Injective φ := smul_right_injective E4 (by norm_num : (1 / 2 : ℝ) ≠ 0)
      have hnorm : ∀ y : E4, ‖φ y‖ = ‖y‖ / 2 := fun y => by
        simp only [hφ, norm_smul, Real.norm_eq_abs]
        rw [abs_of_pos (by norm_num)]
        ring
      have hZc : (W.image φ).card = 25 := by rw [Finset.card_image_of_injective _ hinj, hWc]
      have hZn : ∀ z ∈ W.image φ, 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 1.021 := by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        rw [hnorm]
        exact ⟨by linarith [(hY y (hWY y hy)).1], by linarith [hτW y hy]⟩
      have hZs : SepSet 1 (W.image φ) := by
        intro z hz w hw hzw
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hw
        have hne : y ≠ y' := fun hh => hzw (by rw [hh])
        have hd := hsep y (hWY y hy) y' (hWY y' hy') hne
        rw [dist_eq_norm] at hd ⊢
        have e1 : φ y - φ y' = φ (y - y') := by simp only [hφ, smul_sub]
        rw [e1, hnorm]
        linarith
      have hb := hb25 (W.image φ) hZc hZn hZs
      rw [Finset.sum_image (fun a _ b _ hab => hinj hab)] at hb
      have hlow : ∑ y ∈ W, (1 - 25 * (‖y‖ / 2 - 1) / 4) ≤ ∑ y ∈ W, g ‖φ y‖ :=
        Finset.sum_le_sum (fun y hy => by
          rw [hnorm]
          exact g_lower (by linarith [hτ0 y (hWY y hy)]) (by linarith [hτW y hy]))
      have e : ∑ y ∈ W, (1 - 25 * (‖y‖ / 2 - 1) / 4) = 25 - 25 / 4 * ∑ y ∈ W, (‖y‖ / 2 - 1) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, hWc, Finset.mul_sum]
        simp only [nsmul_eq_mul, Nat.cast_ofNat, mul_one]
        congr 1
        exact Finset.sum_congr rfl fun y _ => by ring
      linarith
    have k2 := key (41 / 40) (-0.456650) 0.75 (-0.443919) (by simp)
    rw [hsum] at k2
    have hN' : (25 : ℝ) ≤ ((Y.filter (fun y => ‖y‖ / 2 ≤ r_w)).card : ℝ) := by exact_mod_cast hN25
    nlinarith

/-- **Proposition 3.8** (`Prop33`), from its certificate and Proposition 3.7, with Lemma 4.1 (a)
taken as a hypothesis. -/
theorem prop_33 (hposA : PosAHyp) (hmixed : PropMixed) (hchk : ThirtyThreeCheck) : Prop33 :=
  prop_33_of hposA (hmixed.1 25 1.021 (by simp)) hchk

end D4Packing.Reduction
