/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.Table2

/-!
# The first 24 slices of Table 2

The certificates of the first 24 slices of Table 2 (`Check241`), and the step of the proof of Lemma
6.7 from `Δ > d` to a lower bound on `Σ (1 − K₁)` through Lemma 6.4 (`core_gen`).
-/

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

/-- The certificates of the first 24 slices of Table 2 (the slice ending at `R = 2.385` with counts
of Lemma C.4) exclude (6.2) with `N = 24` and the parameters `(R, ū, a, b)` of the slice. -/
def Check241 : Prop := ∀ e ∈ tab241, ¬ Pole25Sol 24 e.h e.a e.b e.R

/-- The step of the proof of Lemma 6.7: if 24 points have norms `s_i ∈ [2, 2.11525]` and
`Δ = Σ (s_i − 2) > d` with `jM < d < (j + 1)M`, `M = 0.11525`, then Lemma 6.4 gives
`Σ (1 − K₁(s_i)) ≥ j𝓛(M) + 𝓛(d − jM)`, here in the form
`X < j𝓛(M) + 𝓛(d − jM) → X < Σ (1 − K₁(s_i))`. -/
theorem core_gen (y : Fin 24 → E4) (hy : ∀ i, 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.11525) (d X : ℝ) (j : ℕ)
    (hd1 : (j : ℝ) * 0.11525 < d) (hd2 : d < ((j : ℝ) + 1) * 0.11525)
    (hΔ : d < ∑ i, (‖y i‖ - 2))
    (hnum : X < (j : ℝ) * (1 - K1 2.11525) + (1 - K1 (2 + (d - (j : ℝ) * 0.11525)))) :
    X < ∑ i, (1 - K1 ‖y i‖) := by
  have hdpos : 0 < d := lt_of_le_of_lt (by positivity) hd1
  have hL : 1 ≤ ∑ i : Fin 24, (‖y i‖ - (fun _ : Unit => (2 : ℝ)) ((fun _ => ()) i)) /
      (fun _ : Unit => d) ((fun _ => ()) i) := by
    simp only; rw [← sum_div, le_div_iff₀ hdpos]; linarith
  obtain ⟨t', ht', hle⟩ := finite_apply (fun i => ‖y i‖) (fun _ : Fin 24 => ()) (fun _ => (2 : ℝ))
    (fun _ => (2.11525 : ℝ)) (fun _ => d) K1 (fun _ => hdpos) (fun _ => by norm_num) (fun i => hy i)
    (fun _ => K1_convexOn.subset (fun x hx => Set.mem_Ici.mpr hx.1) (convex_Icc _ _))
    (fun _ => K1_antitoneOn.mono (fun x hx => Set.mem_Ici.mpr hx.1))
        (fun _ => K1_continuous.continuousOn) hL
  set c : Unit → ℝ := fun _ => (2.11525 - 2) / d with hc
  set W : Unit → ℝ → ℝ := fun _ t => K1 (2 + d * t) with hW
  obtain ⟨i0, hi0⟩ := vert_split _ _ t' ht'
  have hcne : ∀ r, c r ≠ 0 := fun r => by simp only [hc]; exact div_ne_zero (by norm_num) hdpos.ne'
  obtain ⟨hsumt, hsumW⟩ := vertex_counts (fun _ : Fin 24 => ()) c hcne W t' i0 hi0
  have hbox := ht'.1 i0
  have hsum1 := ht'.2.1
  rw [← add_sum_erase univ t' (mem_univ i0), hsumt, Fintype.univ_unit, sum_singleton] at hsum1
  have hval : ∑ i, K1 ((fun _ : Unit => (2 : ℝ)) ((fun _ : Fin 24 => ()) i) +
      (fun _ : Unit => d) ((fun _ : Fin 24 => ()) i) * t' i) =
      W () (t' i0) + ∑ i ∈ univ.erase i0, W ((fun _ : Fin 24 => ()) i) (t' i) :=
    (add_sum_erase univ _ (mem_univ i0)).symm
  rw [hval, hsumW, Fintype.univ_unit, sum_singleton] at hle
  set K := ((univ.erase i0).filter (fun i : Fin 24 => () = () ∧ t' i = c ())).card
  have hM : (((univ.erase i0).filter (fun _ : Fin 24 => () = ())).card : ℝ) = 23 := by
    rw [filter_true_of_mem (fun _ _ => rfl), card_erase_of_mem (mem_univ _)]; simp
  rw [hM] at hle
  have hcv : c () = 0.11525 / d := by simp only [hc]; norm_num
  rw [hcv] at hsum1 hle
  have hb1 : t' i0 ≤ 0.11525 / d := by
    have h := hbox.2; simp only at h; rw [show (2.11525 : ℝ) - 2 = 0.11525 by norm_num] at h;
        exact h
  have hb0 : 0 ≤ t' i0 := hbox.1
  have hK : K = j := by
    have e1 : (K : ℝ) * 0.11525 ≤ d := by
      have h4 : (K : ℝ) * 0.11525 / d ≤ 1 := by rw [mul_div_assoc]; linarith
      rwa [div_le_one hdpos] at h4
    have e2 : d ≤ ((K : ℝ) + 1) * 0.11525 := by
      have : 1 - (K : ℝ) * (0.11525 / d) ≤ 0.11525 / d := by linarith
      have h3 : 1 ≤ ((K : ℝ) + 1) * (0.11525 / d) := by linarith
      rw [← mul_div_assoc, le_div_iff₀ hdpos] at h3; linarith
    have k1 : (K : ℝ) < j + 1 := by
      by_contra h; push Not at h; nlinarith
    have k2 : (j : ℝ) < K + 1 := by
      by_contra h; push Not at h; nlinarith
    have : K < j + 1 := by exact_mod_cast k1
    have : j < K + 1 := by exact_mod_cast k2
    omega
  rw [hK] at hsum1 hle
  have ht0 : t' i0 = 1 - (j : ℝ) * (0.11525 / d) := by linarith
  simp only [hW] at hle
  have e3 : d * t' i0 = d - (j : ℝ) * 0.11525 := by rw [ht0]; field_simp
  have e4 : 2 + d * (0.11525 / d) = (2.11525 : ℝ) := by field_simp; norm_num
  rw [e3, e4, mul_zero, add_zero, K1_two] at hle
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; linarith

end D4Packing.CasePairs
