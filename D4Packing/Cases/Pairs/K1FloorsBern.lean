/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.Basic

/-!
# Lemma 3.6: the numbers `q_u`

The numbers `q_u = (G − K₁)/(1 − G)` at `2 + u` of the proof of Lemma 3.6 for `u = R₂₈, …, R₃₂`, and
the bounds `K₁ ≤ (1 + q_u)G − q_u` on `[2, 2 + u]`, each by a Bernstein form of degree 6 with
nonnegative coefficients.
-/

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset

/-- `q_u = (G − K₁)/(1 − G)` at `2 + u`, as in the proof of Lemma 3.6. -/
noncomputable def qu (u : ℝ) : ℝ := (G (2 + u) - K1 (2 + u)) / (1 - G (2 + u))

theorem q28_eq : qu (11/50 : ℝ) = (33747366878721/347340800000000 : ℝ) := by
  unfold qu; rw [K1_P (by norm_num) (by norm_num), G_eq (by norm_num)]; unfold P; norm_num

/-- `K₁ ≤ (1 + q)G − q` on `[2, 2 + 0.22]` for `q = q_{0.22}`: the Bernstein form of degree 6 on
`[0, 0.22]` of `((1 + q)(1 − δ/0.64)² − q − P(δ))/δ` has nonnegative coefficients. -/
theorem bern28 (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ (11/50 : ℝ)) :
    P δ ≤ (1 + (33747366878721/347340800000000 : ℝ)) *
        (1 - 25 / 16 * δ) ^ 2 - (33747366878721/347340800000000 : ℝ) := by
  obtain ⟨t, rfl, t0, t1⟩ : ∃ t : ℝ, δ = (11/50 : ℝ) * t ∧ 0 ≤ t ∧ t ≤ 1 :=
    ⟨δ / (11/50 : ℝ), by field_simp, by positivity, by rw [div_le_one (by norm_num)]; exact h1⟩
  have u0 : 0 ≤ 1 - t := by linarith
  have key : (1 + (33747366878721/347340800000000 : ℝ)) *
      (1 - 25 / 16 * ((11/50 : ℝ) * t)) ^ 2 - (33747366878721/347340800000000 : ℝ) - P
      ((11/50 : ℝ) * t) =
      (317648357897717/5557452800000000 : ℝ) * (t ^ 1 * (1 - t) ^ 6) +
          (96631328332291577/355676979200000000 : ℝ) * (t ^ 2 * (1 - t) ^ 5) +
          (183551945368125213/355676979200000000 : ℝ) * (t ^ 3 * (1 - t) ^ 4) +
          (86988690109189341/177838489600000000 : ℝ) * (t ^ 4 * (1 - t) ^ 3) +
          (41102189667186109/177838489600000000 : ℝ) * (t ^ 5 * (1 - t) ^ 2) +
          (3095086544935737/71135395840000000 : ℝ) * (t ^ 6 * (1 - t) ^ 1) + (0 : ℝ) *
          (t ^ 7 * (1 - t) ^ 0) := by
    unfold P; ring
  have e0 : 0 ≤ t ^ 1 * (1 - t) ^ 6 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  have e1 : 0 ≤ t ^ 2 * (1 - t) ^ 5 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  have e2 : 0 ≤ t ^ 3 * (1 - t) ^ 4 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  have e3 : 0 ≤ t ^ 4 * (1 - t) ^ 3 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  have e4 : 0 ≤ t ^ 5 * (1 - t) ^ 2 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  have e5 : 0 ≤ t ^ 6 * (1 - t) ^ 1 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  have e6 : 0 ≤ t ^ 7 * (1 - t) ^ 0 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  linarith [key, e0, e1, e2, e3, e4, e5, e6]

theorem q29_eq : qu (8/25 : ℝ) = (401907/6250000 : ℝ) := by
  unfold qu; rw [K1_P (by norm_num) (by norm_num), G_eq (by norm_num)]; unfold P; norm_num

/-- `K₁ ≤ (1 + q)G − q` on `[2, 2 + 0.32]` for `q = q_{0.32}`: the Bernstein form of degree 6 on
`[0, 0.32]` of `((1 + q)(1 − δ/0.64)² − q − P(δ))/δ` has nonnegative coefficients. -/
theorem bern29 (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ (8/25 : ℝ)) :
    P δ ≤ (1 + (401907/6250000 : ℝ)) * (1 - 25 / 16 * δ) ^ 2 - (401907/6250000 : ℝ) := by
  obtain ⟨t, rfl, t0, t1⟩ : ∃ t : ℝ, δ = (8/25 : ℝ) * t ∧ 0 ≤ t ∧ t ≤ 1 :=
    ⟨δ / (8/25 : ℝ), by field_simp, by positivity, by rw [div_le_one (by norm_num)]; exact h1⟩
  have u0 : 0 ≤ 1 - t := by linarith
  have key : (1 + (401907/6250000 : ℝ)) *
      (1 - 25 / 16 * ((8/25 : ℝ) * t)) ^ 2 - (401907/6250000 : ℝ) - P ((8/25 : ℝ) * t) =
      (724949/6250000 : ℝ) * (t ^ 1 * (1 - t) ^ 6) + (13424299/25000000 : ℝ) *
          (t ^ 2 * (1 - t) ^ 5) + (24779131/25000000 : ℝ) * (t ^ 3 * (1 - t) ^ 4) +
          (11354967/12500000 : ℝ) * (t ^ 4 * (1 - t) ^ 3) + (5149283/12500000 : ℝ) *
          (t ^ 5 * (1 - t) ^ 2) + (368327/5000000 : ℝ) * (t ^ 6 * (1 - t) ^ 1) + (0 : ℝ) *
          (t ^ 7 * (1 - t) ^ 0) := by
    unfold P; ring
  have e0 : 0 ≤ t ^ 1 * (1 - t) ^ 6 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  have e1 : 0 ≤ t ^ 2 * (1 - t) ^ 5 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  have e2 : 0 ≤ t ^ 3 * (1 - t) ^ 4 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  have e3 : 0 ≤ t ^ 4 * (1 - t) ^ 3 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  have e4 : 0 ≤ t ^ 5 * (1 - t) ^ 2 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  have e5 : 0 ≤ t ^ 6 * (1 - t) ^ 1 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  have e6 : 0 ≤ t ^ 7 * (1 - t) ^ 0 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  linarith [key, e0, e1, e2, e3, e4, e5, e6]

theorem q30_eq : qu (2/5 : ℝ) = (2925089649/70400000000 : ℝ) := by
  unfold qu; rw [K1_P (by norm_num) (by norm_num), G_eq (by norm_num)]; unfold P; norm_num

/-- `K₁ ≤ (1 + q)G − q` on `[2, 2 + 0.4]` for `q = q_{0.4}`: the Bernstein form of degree 6 on
`[0, 0.4]` of `((1 + q)(1 − δ/0.64)² − q − P(δ))/δ` has nonnegative coefficients. -/
theorem bern30 (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ (2/5 : ℝ)) :
    P δ ≤ (1 + (2925089649/70400000000 : ℝ)) *
        (1 - 25 / 16 * δ) ^ 2 - (2925089649/70400000000 : ℝ) := by
  obtain ⟨t, rfl, t0, t1⟩ : ∃ t : ℝ, δ = (2/5 : ℝ) * t ∧ 0 ≤ t ∧ t ≤ 1 :=
    ⟨δ / (2/5 : ℝ), by field_simp, by positivity, by rw [div_le_one (by norm_num)]; exact h1⟩
  have u0 : 0 ≤ 1 - t := by linarith
  have key : (1 + (2925089649/70400000000 : ℝ)) *
      (1 - 25 / 16 * ((2/5 : ℝ) * t)) ^ 2 - (2925089649/70400000000 : ℝ) - P ((2/5 : ℝ) * t) =
      (1953563267/11264000000 : ℝ) * (t ^ 1 * (1 - t) ^ 6) + (28234314781/36044800000 : ℝ) *
          (t ^ 2 * (1 - t) ^ 5) + (10130364621/7208960000 : ℝ) * (t ^ 3 * (1 - t) ^ 4) +
          (22365341649/18022400000 : ℝ) * (t ^ 4 * (1 - t) ^ 3) + (9641111129/18022400000 : ℝ) *
          (t ^ 5 * (1 - t) ^ 2) + (16046389317/180224000000 : ℝ) * (t ^ 6 * (1 - t) ^ 1) + (0 : ℝ) *
          (t ^ 7 * (1 - t) ^ 0) := by
    unfold P; ring
  have e0 : 0 ≤ t ^ 1 * (1 - t) ^ 6 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  have e1 : 0 ≤ t ^ 2 * (1 - t) ^ 5 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  have e2 : 0 ≤ t ^ 3 * (1 - t) ^ 4 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  have e3 : 0 ≤ t ^ 4 * (1 - t) ^ 3 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  have e4 : 0 ≤ t ^ 5 * (1 - t) ^ 2 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  have e5 : 0 ≤ t ^ 6 * (1 - t) ^ 1 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  have e6 : 0 ≤ t ^ 7 * (1 - t) ^ 0 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  linarith [key, e0, e1, e2, e3, e4, e5, e6]

theorem q31_eq : qu (47/100 : ℝ) = (143746715000723/5662310400000000 : ℝ) := by
  unfold qu; rw [K1_P (by norm_num) (by norm_num), G_eq (by norm_num)]; unfold P; norm_num

/-- `K₁ ≤ (1 + q)G − q` on `[2, 2 + 0.47]` for `q = q_{0.47}`: the Bernstein form of degree 6 on
`[0, 0.47]` of `((1 + q)(1 − δ/0.64)² − q − P(δ))/δ` has nonnegative coefficients. -/
theorem bern31 (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ (47/100 : ℝ)) :
    P δ ≤ (1 + (143746715000723/5662310400000000 : ℝ)) *
        (1 - 25 / 16 * δ) ^ 2 - (143746715000723/5662310400000000 : ℝ) := by
  obtain ⟨t, rfl, t0, t1⟩ : ∃ t : ℝ, δ = (47/100 : ℝ) * t ∧ 0 ≤ t ∧ t ≤ 1 :=
    ⟨δ / (47/100 : ℝ), by field_simp, by positivity, by rw [div_le_one (by norm_num)]; exact h1⟩
  have u0 : 0 ≤ 1 - t := by linarith
  have key : (1 + (143746715000723/5662310400000000 : ℝ)) *
      (1 - 25 / 16 * ((47/100 : ℝ) * t)) ^ 2 - (143746715000723/5662310400000000 : ℝ) - P
      ((47/100 : ℝ) * t) =
      (41226079924696067/181193932800000000 : ℝ) * (t ^ 1 * (1 - t) ^ 6) +
          (23220765522892094579/23192823398400000000 : ℝ) * (t ^ 2 * (1 - t) ^ 5) +
          (40343503611679266751/23192823398400000000 : ℝ) * (t ^ 3 * (1 - t) ^ 4) +
          (17008219691639558207/11596411699200000000 : ℝ) * (t ^ 4 * (1 - t) ^ 3) +
          (6830059500868002943/11596411699200000000 : ℝ) * (t ^ 5 * (1 - t) ^ 2) +
          (404225569638968819/4638564679680000000 : ℝ) * (t ^ 6 * (1 - t) ^ 1) + (0 : ℝ) *
          (t ^ 7 * (1 - t) ^ 0) := by
    unfold P; ring
  have e0 : 0 ≤ t ^ 1 * (1 - t) ^ 6 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  have e1 : 0 ≤ t ^ 2 * (1 - t) ^ 5 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  have e2 : 0 ≤ t ^ 3 * (1 - t) ^ 4 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  have e3 : 0 ≤ t ^ 4 * (1 - t) ^ 3 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  have e4 : 0 ≤ t ^ 5 * (1 - t) ^ 2 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  have e5 : 0 ≤ t ^ 6 * (1 - t) ^ 1 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  have e6 : 0 ≤ t ^ 7 * (1 - t) ^ 0 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  linarith [key, e0, e1, e2, e3, e4, e5, e6]

theorem q32_eq : qu (53/100 : ℝ) = (80768810850667/5242880000000000 : ℝ) := by
  unfold qu; rw [K1_P (by norm_num) (by norm_num), G_eq (by norm_num)]; unfold P; norm_num

/-- `K₁ ≤ (1 + q)G − q` on `[2, 2 + 0.53]` for `q = q_{0.53}`: the Bernstein form of degree 6 on
`[0, 0.53]` of `((1 + q)(1 − δ/0.64)² − q − P(δ))/δ` has nonnegative coefficients. -/
theorem bern32 (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ (53/100 : ℝ)) :
    P δ ≤ (1 + (80768810850667/5242880000000000 : ℝ)) *
        (1 - 25 / 16 * δ) ^ 2 - (80768810850667/5242880000000000 : ℝ) := by
  obtain ⟨t, rfl, t0, t1⟩ : ∃ t : ℝ, δ = (53/100 : ℝ) * t ∧ 0 ≤ t ∧ t ≤ 1 :=
    ⟨δ / (53/100 : ℝ), by field_simp, by positivity, by rw [div_le_one (by norm_num)]; exact h1⟩
  have u0 : 0 ≤ 1 - t := by linarith
  have key : (1 + (80768810850667/5242880000000000 : ℝ)) *
      (1 - 25 / 16 * ((53/100 : ℝ) * t)) ^ 2 - (80768810850667/5242880000000000 : ℝ) - P
      ((53/100 : ℝ) * t) =
      (45818845284089049/167772160000000000 : ℝ) * (t ^ 1 * (1 - t) ^ 6) +
          (5020683324327525687/4294967296000000000 : ℝ) * (t ^ 2 * (1 - t) ^ 5) +
          (8410177685640031379/4294967296000000000 : ℝ) * (t ^ 3 * (1 - t) ^ 4) +
          (3343451296143720467/2147483648000000000 : ℝ) * (t ^ 4 * (1 - t) ^ 3) +
          (1210400753656398291/2147483648000000000 : ℝ) * (t ^ 5 * (1 - t) ^ 2) +
          (1434055937996826847/21474836480000000000 : ℝ) * (t ^ 6 * (1 - t) ^ 1) + (0 : ℝ) *
          (t ^ 7 * (1 - t) ^ 0) := by
    unfold P; ring
  have e0 : 0 ≤ t ^ 1 * (1 - t) ^ 6 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  have e1 : 0 ≤ t ^ 2 * (1 - t) ^ 5 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  have e2 : 0 ≤ t ^ 3 * (1 - t) ^ 4 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  have e3 : 0 ≤ t ^ 4 * (1 - t) ^ 3 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  have e4 : 0 ≤ t ^ 5 * (1 - t) ^ 2 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  have e5 : 0 ≤ t ^ 6 * (1 - t) ^ 1 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  have e6 : 0 ≤ t ^ 7 * (1 - t) ^ 0 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg u0 _)
  linarith [key, e0, e1, e2, e3, e4, e5, e6]

end D4Packing.CasePairs
