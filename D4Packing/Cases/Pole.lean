/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Common

/-!
# Lemma 6.5: the pole

Lemma 6.5 (`lem_pole`): if the system (6.2) has no solution (`Pole25Sol`) and the numbers satisfy
(6.1), then `N` points with norms in `[2, I]` and a pole with norm in `[2, R]`, all at mutual
distances at least `2`, have `Σ_i (s_i − 2) > d`. The mark bound `ū` of the paper is `h` here.
-/

namespace D4Packing.Cases

open D4Packing.PackingBounds Real Finset
open scoped InnerProductSpace

theorem norm_dir {p : E4} (hp : 0 < ‖p‖) : ‖dir p‖ = 1 := by
  unfold dir; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp.ne']

/-- The first display of the proof of Lemma 6.5: `κ(2 + δ, 2 + δ') ≤ 1/2 + (δ + δ')/4` for
`δ, δ' ≥ 0`. -/
theorem kap_pole_pair {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    kap (2 + p) (2 + q) ≤ 1 / 2 + (p + q) / 4 := by
  have hid : kap (2 + p) (2 + q) =
      (2 + p + q) / 4 - p * q * (6 + p + q) / (4 * (2 + p) * (2 + q)) := by
    unfold kap; field_simp; ring
  have : 0 ≤ p * q * (6 + p + q) / (4 * (2 + p) * (2 + q)) := by positivity
  rw [hid]; linarith

/-- The identity `κ(s, R) = R/4 + (s − 2)(1 + (4 − R²)/(2s))/(2R)` of the proof of Lemma 6.5. -/
theorem kap_sR (s R : ℝ) (hs : s ≠ 0) (hR : R ≠ 0) :
    kap s R = R / 4 + (s - 2) * ((1 + (4 - R ^ 2) / (2 * s)) / (2 * R)) := by
  unfold kap; field_simp; ring

/-- The last step of the proof of Lemma 6.5: for `s = 2 + δ ≤ z`, `δ ≥ 0`, `R ≥ 2`, `d, b > 0`,
`d(1 + (4 − R²)/(2z)) ≤ 2Rb` and `δ ≤ du`, `κ(s, R) ≤ R/4 + bu`. -/
theorem kap_pole_star {δ R z d b u : ℝ} (hδ : 0 ≤ δ) (hR : 2 ≤ R) (hsz : 2 + δ ≤ z) (hd : 0 < d)
    (hb : 0 < b)
    (P4 : d * (1 + (4 - R ^ 2) / (2 * z)) ≤ 2 * R * b) (hdu : δ ≤ d * u) :
    kap (2 + δ) R ≤ R / 4 + b * u := by
  have hs0 : 0 < 2 + δ := by linarith
  have hz0 : 0 < z := by linarith
  have hR0 : 0 < R := by linarith
  rw [kap_sR _ _ hs0.ne' hR0.ne']
  simp only [add_sub_cancel_left]
  -- `F(s) ≤ F(z)` for `F(t) = 1 + (4 − R²)/(2t)`
  have hF : (4 - R ^ 2) / (2 * (2 + δ)) ≤ (4 - R ^ 2) / (2 * z) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact mul_le_mul_of_nonpos_left (by linarith) (by nlinarith)
  -- `F(z)/(2R) ≤ b/d`
  have hFz : (1 + (4 - R ^ 2) / (2 * z)) / (2 * R) ≤ b / d := by
    rw [div_le_div_iff₀ (by positivity) hd]; linarith
  have h1 : δ * ((1 + (4 - R ^ 2) / (2 * (2 + δ))) / (2 * R)) ≤ δ * (b / d) := by
    apply mul_le_mul_of_nonneg_left _ hδ
    exact le_trans (div_le_div_of_nonneg_right (by linarith) (by positivity)) hFz
  have h2 : δ * (b / d) ≤ b * u := by
    rw [mul_div_assoc', div_le_iff₀ hd]; nlinarith
  linarith

/-- The system (6.2) has a solution: unit vectors `x_1, …, x_N, x_*` of `ℝ⁴` and numbers
`0 ≤ u_i ≤ ū` with `Σ_i u_i = 1` such that `x_ij ≤ 1/2 + a(u_i + u_j)` for `i ≠ j` and
`x_{i*} ≤ R/4 + b u_i` (`ū` is `h`). -/
def Pole25Sol (N : ℕ) (h a b R : ℝ) : Prop :=
  ∃ (x : Fin N → E4) (xs : E4) (u : Fin N → ℝ),
      (∀ i, ‖x i‖ = 1) ∧ ‖xs‖ = 1 ∧ (∀ i, 0 ≤ u i ∧ u i ≤ h) ∧
    ∑ i, u i = 1 ∧ (∀ i j, i ≠ j → ⟪x i, x j⟫_ℝ ≤ 1 / 2 + a * (u i + u j)) ∧
    ∀ i, ⟪x i, xs⟫_ℝ ≤ R / 4 + b * u i

/-- **Lemma 6.5.** Let `N ≥ 1`, `2 < I ≤ 2.64` and `2 ≤ R ≤ 2.64`, and let `d, ū, a, b > 0` satisfy
(6.1): `ū d ≥ min{d, I − 2}`, `N ū ≥ 1`, `a ≥ d/4` and `d(1 + (4 − R²)/(2z)) ≤ 2Rb`, where
`z = 2 + min{d, I − 2}`. Suppose that there are no unit vectors `x_1, …, x_N, x_*` of `ℝ⁴` and
numbers `0 ≤ u_i ≤ ū` with `Σ_i u_i = 1` such that `x_ij ≤ 1/2 + a(u_i + u_j)` for `i ≠ j` and
`x_{i*} ≤ R/4 + b u_i` (6.2). If `N + 1` points `y_1, …, y_N, y_*` of `ℝ⁴` at mutual distances at
least `2` have norms `s_i = |y_i| ∈ [2, I]` and `|y_*| ∈ [2, R]`, then `Σ_{i ≤ N} (s_i − 2) > d`.
(`ū` is `h`; the hypotheses `N ≥ 1`, `2 < I`, `ū > 0` and `a > 0` are not used.) -/
theorem lem_pole (N : ℕ) (_hN : 1 ≤ N) (I R d h a b : ℝ) (_hI2 : 2 < I) (hI : I ≤ 2.64)
    (hR2 : 2 ≤ R)
    (_hR : R ≤ 2.64) (hd : 0 < d) (_hh : 0 < h) (_ha : 0 < a) (hb : 0 < b)
    (P1 : min d (I - 2) ≤ h * d) (P2 : 1 ≤ (N : ℝ) * h) (P3 : d / 4 ≤ a)
    (P4 : d * (1 + (4 - R ^ 2) / (2 * (2 + min d (I - 2)))) ≤ 2 * R * b)
    (hno : ¬ Pole25Sol N h a b R)
    (y : Fin N → E4) (ys : E4) (hsep : ∀ i j, i ≠ j → 2 ≤ dist (y i) (y j))
        (hsep' : ∀ i, 2 ≤ dist (y i) ys)
    (hy : ∀ i, 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ I) (hys : 2 ≤ ‖ys‖ ∧ ‖ys‖ ≤ R) :
    d < ∑ i, (‖y i‖ - 2) := by
  by_contra hc
  push Not at hc
  set δ : Fin N → ℝ := fun i => ‖y i‖ - 2 with hδdef
  have hδ0 : ∀ i, 0 ≤ δ i := fun i => by simp only [hδdef]; linarith [(hy i).1]
  have hδm : ∀ i, δ i ≤ min d (I - 2) := fun i =>
    le_min (le_trans (Finset.single_le_sum (fun j _ => hδ0 j) (Finset.mem_univ i)) hc)
      (by simp only [hδdef]; linarith [(hy i).2])
  have hlo : ∀ i, δ i / d ≤ h := fun i => by
    rw [div_le_iff₀ hd]; linarith [hδm i]
  have hsumlo : ∑ i, δ i / d ≤ 1 := by
    rw [← Finset.sum_div, div_le_one hd]; exact hc
  have hsumhi : 1 ≤ ∑ _i : Fin N, h := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; exact P2
  obtain ⟨u, hu, hsum⟩ := raise (fun i => δ i / d) (fun _ => h) hlo hsumlo hsumhi
  have hdu : ∀ i, δ i ≤ d * u i := fun i => by
    have := (hu i).1; rw [div_le_iff₀ hd] at this; linarith
  have hu0 : ∀ i, 0 ≤ u i := fun i => le_trans (div_nonneg (hδ0 i) hd.le) (hu i).1
  have hs : ∀ i, ‖y i‖ = 2 + δ i := fun i => by simp only [hδdef]; ring
  apply hno
  refine ⟨fun i => dir (y i), dir ys, u, fun i => norm_dir (by linarith [(hy i).1]),
    norm_dir (by linarith [hys.1]), fun i => ⟨hu0 i, (hu i).2⟩, hsum, ?_, ?_⟩
  · intro i j hij
    have hk := inner_dir_le_kap (hy i).1 (hy j).1 (hsep i j hij)
    rw [hs i, hs j] at hk
    have h1 := kap_pole_pair (hδ0 i) (hδ0 j)
    have h2 : (δ i + δ j) / 4 ≤ a * (u i + u j) := by
      have : (δ i + δ j) / 4 ≤ d / 4 * (u i + u j) := by linarith [hdu i, hdu j]
      exact le_trans this (mul_le_mul_of_nonneg_right P3 (by linarith [hu0 i, hu0 j]))
    linarith
  · intro i
    have hk := inner_dir_le_kap (hy i).1 hys.1 (hsep' i)
    have hm := kap_mono_right (hy i).1 (le_trans (hy i).2 hI) hys.1 hys.2
    rw [hs i] at hk hm
    have hz : 2 + δ i ≤ 2 + min d (I - 2) := by linarith [hδm i]
    have hst := kap_pole_star (hδ0 i) hR2 hz hd hb P4 (hdu i)
    linarith

end D4Packing.Cases
