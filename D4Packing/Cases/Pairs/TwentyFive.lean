/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.FixedSteps
import D4Packing.Cases.Pairs.OnePole
import D4Packing.Cases.Pairs.K1Floors

/-!
# Proposition 6.10: twenty-five points

Proposition 6.10 (`prop_25`): `|Y| = 25` gives `Σ K₁ < 24 − 0.0149`, a stronger bound than the
paper's `Σ K₁ < 24`, in the four cases of its proof, through Lemma 6.6, Lemma 6.9, Proposition 3.7
(a), the slices of Table 2 and row (i) of the proof.
-/

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

/-- `K₁(s) ≤ G(s)(1 − 0.53δ)` on `[2, 2.64]`, `δ = s − 2`, from `P(δ) ≤ G(1 − 0.53δ)` (proof of
Proposition 6.10). -/
theorem K1_le_Glin {s : ℝ} (h2 : 2 ≤ s) (h3 : s ≤ 2.64) : K1 s ≤ G s * (1 - 0.53 * (s - 2)) := by
  have hG0 : 0 ≤ G s := G_nonneg s
  have hd : 0 ≤ s - 2 := by linarith
  have hpos : 0 ≤ G s * (1 - 0.53 * (s - 2)) := mul_nonneg hG0 (by nlinarith)
  unfold K1
  apply max_le hpos
  have h1 : 0 ≤ G s * (0.157 * (s - 2) ^ 2) := by positivity
  have h2' : 0 ≤ (s - 2) * (0.0054 + 0.013 * G s ^ 3 + 0.13 * ((s - 2) - 0.34) ^ 2) :=
    mul_nonneg hd (by positivity)
  have e : G s * (1 - 0.53 * (s - 2) - 0.157 * (s - 2) ^ 2) =
      G s * (1 - 0.53 * (s - 2)) - G s * (0.157 * (s - 2) ^ 2) := by ring
  rw [e]; linarith

/-- `K₁ ≤ θG` on `[2.115, 2.64]` with `θ = 1 − 0.53 · 0.115 = 18781/20000`, as in the proof of
Proposition 6.10. -/
theorem K1_le_thetaG {s : ℝ} (h2 : 2.115 ≤ s) (h3 : s ≤ 2.64) : K1 s ≤ 18781 / 20000 * G s := by
  have := K1_le_Glin (by linarith) h3
  have hG0 : 0 ≤ G s := G_nonneg s
  nlinarith

theorem G_sub_K1 {s : ℝ} (h2 : 2 ≤ s) (h3 : s ≤ 2.64) : 0.53 * (s - 2) * G s ≤ G s - K1 s := by
  have := K1_le_Glin h2 h3; nlinarith

/-- Concavity of `χ = 1 − P` on `[0, 0.64]` with `χ(0) = 0`: `χ(δ) ≥ (δ/μ)χ(μ)` for `0 ≤ δ ≤ μ`. -/
theorem P_chord {δ μ : ℝ} (h0 : 0 ≤ δ) (hδμ : δ ≤ μ) (hμ : μ ≤ 0.64) (hμ0 : 0 < μ) :
    δ / μ * (1 - P μ) ≤ 1 - P δ := by
  have h := P_convexOn.convexOn.2 (show (0 : ℝ) ∈ Set.Icc 0 0.64 by norm_num)
    (show μ ∈ Set.Icc (0 : ℝ) 0.64 from ⟨hμ0.le, hμ⟩)
        (sub_nonneg.mpr (div_le_one_of_le₀ hδμ hμ0.le))
    (div_nonneg h0 hμ0.le) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, P_zero, mul_one] at h
  rw [div_mul_cancel₀ δ hμ0.ne'] at h
  nlinarith

/-- The comparison in the last case of the proof of Proposition 6.10: `(μ + 0.236416)χ(μ) − μV₀`
has, in degree 8 on `[0.060, 0.11525]`, a vanishing first Bernstein coefficient and positive
others. -/
theorem bern25 (μ : ℝ) (h0 : 0.060 ≤ μ) (h1 : μ ≤ 0.11525) :
    μ * (4282192404234217983/4194304000000000000 : ℝ) ≤ (μ + 0.236416) * (1 - P μ) := by
  obtain ⟨t, rfl, t0, t1⟩ : ∃ t : ℝ, μ = (3/50 : ℝ) + (221/4000 : ℝ) * t ∧ 0 ≤ t ∧ t ≤ 1 :=
    ⟨(μ - (3/50 : ℝ)) / (221/4000 : ℝ), by field_simp; ring,
        by apply div_nonneg <;> norm_num; linarith,
      by rw [div_le_one (by norm_num)]; norm_num at h1 ⊢; linarith⟩
  have u0 : 0 ≤ 1 - t := by linarith
  have key : ((3/50 : ℝ) + (221/4000 : ℝ) * t + 0.236416) *
      (1 - P ((3/50 : ℝ) + (221/4000 : ℝ) * t)) -
      ((3/50 : ℝ) + (221/4000 : ℝ) * t) * (4282192404234217983/4194304000000000000 : ℝ) =
          (0 : ℝ) * (t ^ 0 * (1 - t) ^ 8) + (125826400872191643273/16777216000000000000000 : ℝ) *
          (t ^ 1 * (1 - t) ^ 7) + (985602796012975544937/16777216000000000000000 : ℝ) *
          (t ^ 2 * (1 - t) ^ 6) + (5218074548685063907221107/26843545600000000000000000 : ℝ) *
          (t ^ 3 * (1 - t) ^ 5) + (303439607274728385385323269/858993459200000000000000000 : ℝ) *
          (t ^ 4 * (1 - t) ^ 4) + (2622007316838206774738567553/6871947673600000000000000000 : ℝ) *
          (t ^ 5 * (1 - t) ^ 3) +
          (13487652627053378798129033773/54975581388800000000000000000 : ℝ) *
          (t ^ 6 * (1 - t) ^ 2) +
          (765787117110266209194059256381/8796093022208000000000000000000 : ℝ) *
          (t ^ 7 * (1 - t) ^ 1) +
          (7411117148380372338683271029049/562949953421312000000000000000000 : ℝ) *
          (t ^ 8 * (1 - t) ^ 0) := by
    unfold P; ring
  have e0 : 0 ≤ t ^ 0 * (1 - t) ^ 8 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  have e1 : 0 ≤ t ^ 1 * (1 - t) ^ 7 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  have e2 : 0 ≤ t ^ 2 * (1 - t) ^ 6 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  have e3 : 0 ≤ t ^ 3 * (1 - t) ^ 5 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  have e4 : 0 ≤ t ^ 4 * (1 - t) ^ 4 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  have e5 : 0 ≤ t ^ 5 * (1 - t) ^ 3 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  have e6 : 0 ≤ t ^ 6 * (1 - t) ^ 2 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  have e7 : 0 ≤ t ^ 7 * (1 - t) ^ 1 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  have e8 : 0 ≤ t ^ 8 * (1 - t) ^ 0 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  linarith [key, e0, e1, e2, e3, e4, e5, e6, e7, e8]

/-- The certificate of row (i) of the proof of Proposition 6.10 excludes (6.2) with `N = 24` and
`(R, ū, a, b) = (2.060, 0.238282, 0.062951, 0.057504)` (row (ii) is the first slice of Table 2, in
`Check241`). -/
def Check25i : Prop := ¬ Pole25Sol 24 0.238282 0.062951 0.057504 2.060

section
variable {y : Fin 25 → E4}

theorem sep_init (hsep : Sep 2 y) : Sep 2 (fun i : Fin 24 => y i.castSucc) :=
  fun _i _j hij => hsep _ _ (fun h => hij (Fin.castSucc_injective _ h))

theorem sep_last (hsep : Sep 2 y) (i : Fin 24) : 2 ≤ dist (y i.castSucc) (y (Fin.last 24)) :=
  hsep _ _ (Fin.castSucc_ne_last i)

end

theorem sum_split_le {n : ℕ} (f : Fin n → ℝ) (k : ℕ) (hk : k ≤ n) (A B : ℝ)
    (hA : ∀ i : Fin n, i.val < k → f i ≤ A) (hB : ∀ i : Fin n, ¬ i.val < k → f i ≤ B) :
    ∑ i, f i ≤ k * A + (n - k : ℕ) * B := by
  rw [← sum_filter_add_sum_filter_not univ (fun i : Fin n => i.val < k)]
  have hc : (univ.filter (fun i : Fin n => ¬ i.val < k)).card = n - k := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
        (fun i : Fin n => i.val < k)
    rw [card_filter_val_lt hk, card_univ, Fintype.card_fin] at this; omega
  have h1 := sum_le_sum (fun i hi =>
      hA i (by simpa using hi) : ∀ i ∈ univ.filter (fun i : Fin n => i.val < k), f i ≤ A)
  have h2 := sum_le_sum (fun i hi =>
      hB i (by simpa using hi) : ∀ i ∈ univ.filter (fun i : Fin n => ¬ i.val < k), f i ≤ B)
  rw [sum_const, card_filter_val_lt hk, nsmul_eq_mul] at h1
  rw [sum_const, hc, nsmul_eq_mul] at h2
  linarith

/-- **Proposition 6.10.** Let `|Y| = 25`. Then `Σ K₁ < 24 − 0.0149`. The paper states `Σ K₁ < 24`;
this theorem proves the stronger bound. (`Y` is 25 points of `ℝ⁴` with
norms `2 ≤ s₁ ≤ … ≤ s₂₅ < ζ` at mutual distances at least `2`; from `Check2302`, `Check241`,
`CheckA`, `Check25i`, Proposition 3.7 and Lemma 5.8 restricted.) -/
theorem prop_25 (hmixed : PropMixed) (hstab : LemStabpoleRestricted) (C2302 : Check2302)
    (C241 : Check241)
    (CA : CheckA) (C25i : Check25i)
    (y : Fin 25 → E4) (hmono : Monotone (fun i => ‖y i‖)) (hnorm : ∀ i, 2 ≤ ‖y i‖ ∧ ‖y i‖ < ζ)
    (hsep : Sep 2 y) : ∑ i, K1 ‖y i‖ < 24 - 0.0149 := by
  have hζ := ζ_lt
  have hn2 : ∀ i, 2 ≤ ‖y i‖ := fun i => (hnorm i).1
  have hn3 : ∀ i, ‖y i‖ ≤ 2.64 := fun i => by linarith [(hnorm i).2]
  have hle : ∀ i j : Fin 25, i.val ≤ j.val → ‖y i‖ ≤ ‖y j‖ := fun i j h =>
      hmono (Fin.mk_le_mk.mpr h)
  set s23 := ‖y ⟨22, by norm_num⟩‖
  set s24 := ‖y ⟨23, by norm_num⟩‖
  set s25 := ‖y (Fin.last 24)‖
  -- case 1: `s₂₃ ≥ 2.115`
  rcases le_or_gt 2.115 s23 with c1 | c1
  · have hb : ∀ i : Fin 25, ¬ i.val < 22 → K1 ‖y i‖ ≤ 0.632 := by
      intro i hi
      have hs : 2.115 ≤ ‖y i‖ := c1.trans (hle _ _ (by simp; omega))
      have := K1_le_thetaG hs (hn3 i)
      have hG : G ‖y i‖ ≤ G 2.115 := G_antitone hs
      have hG2 : G 2.115 = ((2.64 - 2.115) / 0.64) ^ 2 := G_eq (by norm_num)
      have : 18781 / 20000 * G 2.115 < 0.632 := by rw [hG2]; norm_num
      nlinarith
    have := sum_split_le (fun i => K1 ‖y i‖) 22 (by norm_num) 1 0.632
        (fun i _ => K1_le_one (hn2 i)) hb
    norm_num at this; linarith
  -- case 2: `s₂₃ < 2.115 ≤ s₂₄`
  rcases le_or_gt 2.115 s24 with c2 | c2
  · have hin : ∀ i : Fin 25, i.val < 23 → 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.11525 := fun i hi =>
      ⟨hn2 i, by linarith [hle i ⟨22, by norm_num⟩ (by simp; omega)]⟩
    have hout : ∀ i : Fin 25, 23 ≤ i.val → 2.115 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.64 := fun i hi =>
      ⟨c2.trans (hle ⟨23, by norm_num⟩ i (by simp; omega)), hn3 i⟩
    have hG := (lem_2302 C2302 y hsep hin hout).2
    -- `Σ K₁ ≤ Σ_{i ≤ 23} G + θ Σ_{i ≥ 24} G = θ Σ G + (1 − θ) Σ_{i ≤ 23} G ≤ θ Σ G + 23(1 − θ)`
    have key : ∀ i : Fin 25, K1 ‖y i‖ ≤
        18781 / 20000 * G ‖y i‖ + (if i.val < 23 then 1219 / 20000 else 0) := by
      intro i
      by_cases hi : i.val < 23
      · simp only [hi, ite_true]
        have := K1_le_G (hn2 i); have := G_le_one (hn2 i); linarith
      · simp only [hi, ite_false, add_zero]; exact K1_le_thetaG (hout i (by omega)).1 (hn3 i)
    have hs := sum_le_sum (fun i _ => key i : ∀ i ∈ univ, K1 ‖y i‖ ≤ _)
    rw [sum_add_distrib, ← mul_sum, sum_ite, sum_const_zero, add_zero, sum_const,
      card_filter_val_lt (by norm_num : 23 ≤ 25), nsmul_eq_mul] at hs
    norm_num at hs; linarith
  -- the first 24 points and the 25th
  set z : Fin 24 → E4 := fun i => y i.castSucc with hz
  have hsum25 : ∑ i, K1 ‖y i‖ = ∑ i, K1 ‖z i‖ + K1 s25 := Fin.sum_univ_castSucc _
  have hzle : ∀ i : Fin 24, ‖z i‖ ≤ s24 := fun i => hle _ ⟨23, by norm_num⟩ (by simp; omega)
  have h2425 : s24 ≤ s25 := hle _ _ (by simp)
  -- case 3: `s₂₄ < 2.115` and `s₂₅ ≥ 2.115246`
  rcases le_or_gt 2.115246 s25 with c3 | c3
  · have := lem_241 hstab C241 CA z (y (Fin.last 24)) (sep_init hsep) (sep_last hsep)
      (fun i => ⟨hn2 _, by linarith [hzle i]⟩) ⟨c3, by linarith [(hnorm (Fin.last 24)).2]⟩
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    have e : K1 ‖y (Fin.last 24)‖ = K1 s25 := rfl
    have h24 : ((24 : ℕ) : ℝ) = 24 := by norm_num
    rw [h24] at this
    rw [hsum25]; linarith
  -- case 4: `s₂₅ ≤ 2.11525`
  have c4 : s25 ≤ 2.11525 := by linarith
  have hzI : ∀ i : Fin 24, 2 ≤ ‖z i‖ ∧ ‖z i‖ ≤ 2.11525 := fun i => ⟨hn2 _, by linarith [hzle i]⟩
  have hK1z : ∀ i : Fin 24, K1 ‖z i‖ = P (‖z i‖ - 2) := fun i =>
      K1_P (hzI i).1 (by linarith [(hzI i).2])
  have hK125 : K1 s25 = P (s25 - 2) := K1_P (hn2 _) (by linarith)
  -- row (ii), the first slice of Table 2: `Δ > 0.236416`
  have hii : ¬ Pole25Sol 24 0.487494 0.059104 0.048061 2.135 := by
    have := C241 s241_1 (by simp [tab241]); simpa [s241_1] using this
  have hΔ2 := lem_pole 24 (by norm_num) 2.11525 2.135 0.236416 0.487494 0.059104 0.048061
      (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    (by norm_num [min_def]) (by norm_num) (by norm_num) (by norm_num [min_def]) hii z
        (y (Fin.last 24))
    (sep_init hsep) (sep_last hsep) hzI ⟨hn2 _, by linarith⟩
  have hδ0 : ∀ i : Fin 24, 0 ≤ ‖z i‖ - 2 := fun i => by linarith [(hzI i).1]
  have hμ0 : 0 ≤ s25 - 2 := by linarith [hn2 (Fin.last 24)]
  rcases le_or_gt (s25 - 2) 0.042 with ca | ca
  · -- `μ ≤ 0.042`: Proposition 3.7 (a) gives `Σ G < 24`
    have hyi : Function.Injective (fun i => (1 / 2 : ℝ) • y i) :=
        injective_of_sep one_pos (half_sep y hsep)
    have hall : ∀ i, ‖y i‖ ≤ 2.042 := fun i => by
      have := hle i (Fin.last 24) (by simp only [Fin.val_last]; omega); linarith
    have hGs : ∑ i, G ‖y i‖ < 24 := by
      have := hmixed.1 25 1.021 (by simp) (univ.image (fun i => (1 / 2 : ℝ) • y i))
        (by rw [card_image_of_injective _ hyi]; simp)
        (by intro w hw; simp only [mem_image, mem_univ, true_and] at hw; obtain ⟨i, rfl⟩ := hw
            rw [norm_half]; constructor <;> linarith [hn2 i, hall i])
        (sepset_univ (half_sep y hsep))
      rw [sum_image (fun a _ b _ h => hyi h)] at this
      have e : ∀ i, 2 * ‖(1 / 2 : ℝ) • y i‖ = ‖y i‖ := fun i => by rw [norm_half]; ring
      simp only [g, e] at this
      exact this
    have hG042 : G 2.042 = ((2.64 - 2.042) / 0.64) ^ 2 := G_eq (by norm_num)
    have hterm : ∀ i, K1 ‖y i‖ ≤ G ‖y i‖ - 0.53 * (‖y i‖ - 2) * G 2.042 := by
      intro i
      have h1 := G_sub_K1 (hn2 i) (hn3 i)
      have h2 : G 2.042 ≤ G ‖y i‖ := G_antitone (hall i)
      have h3 : 0 ≤ ‖y i‖ - 2 := by linarith [hn2 i]
      nlinarith
    have hs := sum_le_sum (fun i _ => hterm i : ∀ i ∈ univ, K1 ‖y i‖ ≤ _)
    rw [sum_sub_distrib, ← sum_mul, ← mul_sum] at hs
    have hsplit : ∑ i, (‖y i‖ - 2) = ∑ i, (‖z i‖ - 2) + (s25 - 2) :=
      Fin.sum_univ_castSucc (fun i => ‖y i‖ - 2)
    have hGpos : 0 < G 2.042 := by rw [hG042]; norm_num
    have h1 : 0.53 * 0.236416 * G 2.042 < 0.53 * (∑ i, (‖y i‖ - 2)) * G 2.042 := by
      apply mul_lt_mul_of_pos_right _ hGpos; rw [hsplit]; linarith
    have h2 : 0.53 * 0.236416 * G 2.042 > 0.0149 := by rw [hG042]; norm_num
    linarith
  rw [hsum25, hK125, sum_congr rfl (fun i _ => hK1z i)]
  have hR : ∑ i : Fin 24, (1 - P (‖z i‖ - 2)) = 24 - ∑ i : Fin 24, P (‖z i‖ - 2) := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  rcases le_or_gt (s25 - 2) 0.060 with cb | cb
  · -- `0.042 ≤ μ ≤ 0.060`: row (i) gives `Δ > 384/1525`
    have hΔ1 := lem_pole 24 (by norm_num) 2.060 2.060 (384 / 1525) 0.238282 0.062951 0.057504
        (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
      (by norm_num [min_def]) (by norm_num) (by norm_num) (by norm_num [min_def]) C25i z
          (y (Fin.last 24))
      (sep_init hsep) (sep_last hsep) (fun i => ⟨hn2 _, by linarith [hzle i]⟩) ⟨hn2 _, by linarith⟩
    have hchi : ∀ i : Fin 24, (‖z i‖ - 2) / 0.060 * (1 - P 0.060) ≤ 1 - P (‖z i‖ - 2) := fun i =>
      P_chord (hδ0 i) (by linarith [hzle i]) (by norm_num) (by norm_num)
    have hs : (∑ i, (‖z i‖ - 2)) / 0.060 * (1 - P 0.060) ≤ ∑ i : Fin 24, (1 - P (‖z i‖ - 2)) := by
      rw [sum_div, sum_mul]; exact sum_le_sum (fun i _ => hchi i)
    have hmu : P (s25 - 2) ≤ P 0.042 :=
      P_strictAntiOn.antitoneOn ⟨by norm_num, by norm_num⟩ ⟨hμ0, by linarith⟩ ca.le
    have hc06 : 0 < 1 - P 0.060 := by unfold P; norm_num
    have heta : 1 + 0.0149 < (1 - P 0.042) + 384 / 1525 * ((1 - P 0.060) / 0.060) := by
        unfold P; norm_num
    have : 384 / 1525 / 0.060 * (1 - P 0.060) < (∑ i, (‖z i‖ - 2)) / 0.060 * (1 - P 0.060) := by
      apply mul_lt_mul_of_pos_right _ hc06; apply div_lt_div_of_pos_right hΔ1 (by norm_num)
    rw [hR] at hs
    have k1 : ∑ i : Fin 24, P (‖z i‖ - 2) < 24 - 384 / 1525 / 0.060 * (1 - P 0.060) := by linarith
    have k2 : 384 / 1525 / 0.060 * (1 - P 0.060) = 384 / 1525 * ((1 - P 0.060) / 0.060) := by ring
    linarith [k1, k2, heta, hmu]
  · -- `0.060 ≤ μ ≤ 0.11525`: row (ii) and the comparison of degree 8
    set μ := s25 - 2 with hμdef
    have hμpos : 0 < μ := by linarith
    have hchi : ∀ i : Fin 24, (‖z i‖ - 2) / μ * (1 - P μ) ≤ 1 - P (‖z i‖ - 2) := fun i =>
      P_chord (hδ0 i) (by simp only [hμdef]; linarith [hzle i]) (by linarith) hμpos
    have hs : (∑ i, (‖z i‖ - 2)) / μ * (1 - P μ) ≤ ∑ i : Fin 24, (1 - P (‖z i‖ - 2)) := by
      rw [sum_div, sum_mul]; exact sum_le_sum (fun i _ => hchi i)
    have hcμ : 0 < 1 - P μ := by
      have := P_strictAntiOn ⟨le_rfl, by norm_num⟩ ⟨hμpos.le, by linarith⟩ hμpos;
          rw [P_zero] at this; linarith
    have hb := bern25 μ cb.le (by linarith)
    have h1 : 0.236416 / μ * (1 - P μ) < (∑ i, (‖z i‖ - 2)) / μ * (1 - P μ) := by
      apply mul_lt_mul_of_pos_right _ hcμ; apply div_lt_div_of_pos_right hΔ2 hμpos
    have e : 0.236416 / μ * (1 - P μ) + (1 - P μ) = (μ + 0.236416) * (1 - P μ) / μ := by
        field_simp; ring
    have hV : (4282192404234217983 / 4194304000000000000 : ℝ) ≤ (μ + 0.236416) * (1 - P μ) / μ := by
      rw [le_div_iff₀ hμpos]; linarith
    have h2 : (4282192404234217983 / 4194304000000000000 : ℝ) > 1 + 0.0149 := by norm_num
    linarith

end D4Packing.CasePairs
