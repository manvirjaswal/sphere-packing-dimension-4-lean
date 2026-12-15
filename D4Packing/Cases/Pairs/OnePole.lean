/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.Table2Rest

/-!
# Lemmas 6.7 and 6.9: 24 points next to one point

Twenty-four points of norms in `[2, 2.11525]` next to one point of norm `p ∈ [2.115246, 2.64]`, all
at mutual distances at least `2`: Lemma 6.7 (a) on each of the 39 slices of Table 2 (`onepole_a`),
Lemma 6.7 (b) (`onepole_b`), and Lemma 6.9 (`lem_241`).
-/

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

/-- The certificates of the last 15 slices of Table 2 (from `R = 2.398` on, with counts of Lemma C.4
and, for `R > 2.420`, of Lemma C.5) exclude (6.2) with `N = 24` and the parameters `(R, ū, a, b)` of
the slice. -/
def CheckA : Prop := ∀ e ∈ tabA, ¬ Pole25Sol 24 e.h e.a e.b e.R

/-- The loss `𝓛(δ) = 1 − K₁(2 + δ)` of Lemma 6.7. -/
noncomputable def lossL (δ : ℝ) : ℝ := 1 - K1 (2 + δ)

/-- `δ̄ = 0.11525` of Lemma 6.7. -/
noncomputable def δbar : ℝ := 0.11525

/-- The conditions of Lemma 6.5 for the 15 slices of `tabA`. -/
theorem poleA_all : ∀ e ∈ tabA, PoleHyp e := by
  simp only [tabA, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨poleA_1, poleA_2, poleA_3, poleA_4, poleA_5, poleA_6, poleA_7, poleA_8, poleA_9, poleA_10,
      poleA_11,
    poleA_12, poleA_13, poleA_14, poleA_15⟩

/-- The conditions of Lemma 6.5 for all 39 slices of Table 2. -/
theorem pole_hyp (e : Slice241) (he : e ∈ tab241 ∨ e ∈ tabA) : PoleHyp e := by
  rcases he with h | h
  · exact good241_all e h
  · exact poleA_all e h

theorem slice_floor (e : Slice241) (hP : PoleHyp e) : ⌊e.d / δbar⌋₊ = e.j := by
  obtain ⟨-, -, hd, -, -, -, -, -, -, -, hj1, hj2, -, -⟩ := hP
  unfold δbar
  rw [Nat.floor_eq_iff (by positivity), le_div_iff₀ (by norm_num), div_lt_iff₀ (by norm_num)]
  exact ⟨hj1.le, hj2⟩

theorem sum_lossL (y : Fin 24 → E4) : ∑ i, lossL (‖y i‖ - 2) = ∑ i, (1 - K1 ‖y i‖) := by
  apply sum_congr rfl; intro i _; unfold lossL; rw [show (2 : ℝ) + (‖y i‖ - 2) = ‖y i‖ by ring]

theorem lossL_δbar : lossL δbar = 1 - K1 2.11525 := by
  unfold lossL δbar; rw [show (2 : ℝ) + 0.11525 = 2.11525 by norm_num]

theorem lossL_slice (d : ℝ) (j : ℕ) :
    lossL (d - (j : ℝ) * δbar) = 1 - K1 (2 + (d - (j : ℝ) * 0.11525)) := rfl

/-- **Lemma 6.7 (a).** Let 24 points of `ℝ⁴` have norms `s_1, …, s_24 ∈ [2, 2.11525]` and one more
have norm `p ∈ [2.115246, 2.64]`, all at mutual distances at least `2`. Put `δ̄ = 0.11525` and
`𝓛(δ) = 1 − K₁(2 + δ)`. If `p` lies in the slice `[R̲, R]` of Table 2, with the number `d` listed
there, then `Σ_{i ≤ 24} 𝓛(s_i − 2) ≥ j𝓛(δ̄) + 𝓛(d − jδ̄)`, `j = ⌊d/δ̄⌋`. (From the certificates
`Check241` and `CheckA`; the first 24 slices are `tab241`, the last 15 `tabA`.) -/
theorem onepole_a (C : Check241) (CA : CheckA) (e : Slice241) (he : e ∈ tab241 ∨ e ∈ tabA)
    (y : Fin 24 → E4) (ys : E4) (hsep : Sep 2 y) (hsep' : ∀ i, 2 ≤ dist (y i) ys)
    (hy : ∀ i, 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.11525) (hp : e.ℓ ≤ ‖ys‖ ∧ ‖ys‖ ≤ e.R) :
    (⌊e.d / δbar⌋₊ : ℝ) * lossL δbar + lossL (e.d - ⌊e.d / δbar⌋₊ * δbar) ≤ ∑ i,
        lossL (‖y i‖ - 2) := by
  have hP := pole_hyp e he
  rw [slice_floor e hP]
  obtain ⟨hR2, hR264, hd, hh, ha, hb, P1, P2, P3, P4, hj1, hj2, hℓ2, -⟩ := hP
  have hno : ¬ Pole25Sol 24 e.h e.a e.b e.R := by
    rcases he with h | h
    · exact C e h
    · exact CA e h
  have hΔ := lem_pole 24 (by norm_num) 2.11525 e.R e.d e.h e.a e.b (by norm_num)
      (by norm_num) hR2 hR264
    hd hh ha hb P1 P2 P3 P4 hno y ys hsep hsep' hy ⟨by linarith [hp.1], hp.2⟩
  rw [sum_lossL]
  apply le_of_forall_lt
  intro c hc
  refine core_gen y hy e.d c e.j hj1 hj2 hΔ ?_
  rw [lossL_δbar, lossL_slice] at hc
  exact hc

/-- **Lemma 6.7 (b).** Let 24 points of `ℝ⁴` have norms `s_1, …, s_24 ∈ [2, 2.11525]` and one more
have norm `p ∈ [2.115246, 2.64]`, all at mutual distances at least `2`. Then
`Σ_{i ≤ 24} 𝓛(s_i − 2) > 𝓛(S_*)`, with `S_*` as in Lemma 5.8. (From Lemma 5.8 restricted.) -/
theorem onepole_b (hstab : LemStabpoleRestricted) (y : Fin 24 → E4) (ys : E4) (hsep : Sep 2 y)
    (hsep' : ∀ i, 2 ≤ dist (y i) ys) (hy : ∀ i, 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.11525)
    (hp : 2.115246 ≤ ‖ys‖ ∧ ‖ys‖ ≤ 2.64) :
    lossL Sstar < ∑ i, lossL (‖y i‖ - 2) := by
  have hΔ := hstab y ys hsep hsep' hy (by linarith [hp.1]) hp.2
  have hS : Sstar < 0.11525 := by unfold Sstar; norm_num
  have hS0 : 0 < Sstar := by unfold Sstar; norm_num
  set m := min (∑ i, (‖y i‖ - 2)) 0.11525 with hm
  have hm1 : Sstar < m := lt_min hΔ hS
  set d := (Sstar + m) / 2 with hd
  have hd1 : Sstar < d := by linarith
  have hd2 : d < m := by linarith
  have hdΔ : d < ∑ i, (‖y i‖ - 2) := lt_of_lt_of_le hd2 (min_le_left _ _)
  have hdM : d < 0.11525 := lt_of_lt_of_le hd2 (min_le_right _ _)
  have hz := ζ_bounds
  have hK : K1 (2 + d) < K1 (2 + Sstar) :=
    K1_strictAntiOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  rw [sum_lossL]
  refine core_gen y hy d (lossL Sstar) 0 (by simp only [Nat.cast_zero, zero_mul]; linarith)
    (by simp only [Nat.cast_zero, zero_add, one_mul]; linarith) hdΔ ?_
  unfold lossL
  simp only [Nat.cast_zero, zero_mul, zero_add, sub_zero]
  linarith

/-- Lemma 6.7, parts (a) and (b) together. -/
theorem lem_onepole (hstab : LemStabpoleRestricted) (C : Check241) (CA : CheckA)
    (y : Fin 24 → E4) (ys : E4) (hsep : Sep 2 y) (hsep' : ∀ i, 2 ≤ dist (y i) ys)
    (hy : ∀ i, 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.11525) (hp : 2.115246 ≤ ‖ys‖ ∧ ‖ys‖ ≤ 2.64) :
    (∀ e ∈ tab241 ++ tabA, e.ℓ ≤ ‖ys‖ → ‖ys‖ ≤ e.R →
      (⌊e.d / δbar⌋₊ : ℝ) * lossL δbar + lossL (e.d - ⌊e.d / δbar⌋₊ * δbar) ≤ ∑ i,
          lossL (‖y i‖ - 2)) ∧
    lossL Sstar < ∑ i, lossL (‖y i‖ - 2) :=
  ⟨fun e he h1 h2 => onepole_a C CA e (List.mem_append.mp he) y ys hsep hsep' hy ⟨h1, h2⟩,
    onepole_b hstab y ys hsep hsep' hy hp⟩

theorem K1_2493 : K1 2.493552 = P 0.493552 := by rw [K1_P' (by norm_num) (by norm_num)]; norm_num

theorem K1_2493_gt : (0.0324 : ℝ) < K1 2.493552 := by rw [K1_2493]; unfold P; norm_num

theorem lossL_Sstar_gt : K1 2.493552 + 0.0324 < lossL Sstar := by
  unfold lossL Sstar
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

/-- Remark 6.8: `2K₁(2.493552) < 𝓛(S_*)`. -/
theorem two_K1_2493_lt : 2 * K1 2.493552 < lossL Sstar := by
  unfold lossL Sstar
  simp (disch := norm_num) only [K1_P']
  unfold P; norm_num

/-- **Lemma 6.9.** Let 24 points of `ℝ⁴` have norms in `[2, 2.11525]` and one more have norm
`p ∈ [2.115246, 2.64]`, all at mutual distances at least `2`. Then
`Σ_{i ≤ 24} (1 − K₁(s_i)) > K₁(p) + 0.0324`. The paper states `Σ_{i ≤ 24} (1 − K₁(s_i)) > K₁(p)`;
this theorem proves the stronger bound. (From `Check241`, `CheckA` and Lemma 5.8 restricted.) -/
theorem lem_241 (hstab : LemStabpoleRestricted) (C : Check241) (CA : CheckA) (y : Fin 24 → E4)
    (ys : E4)
    (hsep : Sep 2 y) (hsep' : ∀ i, 2 ≤ dist (y i) ys) (hy : ∀ i, 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.11525)
    (hp : 2.115246 ≤ ‖ys‖ ∧ ‖ys‖ ≤ 2.64) :
    K1 ‖ys‖ + 0.0324 < ∑ i, (1 - K1 ‖y i‖) := by
  rw [← sum_lossL]
  rcases le_or_gt ‖ys‖ 2.493552 with hle | hgt
  · -- `p` in a slice `[ℓ, R]`: Lemma 6.7 (a), and the closing number exceeds `K₁(ℓ) + 0.0324`
    obtain ⟨e, u, hmem, hP, hCl, hℓ, hR, -, -, -, hu⟩ := cover2624 ‖ys‖ hp.1 hle
    have ha := onepole_a C CA e hmem y ys hsep hsep' hy ⟨hℓ, hR⟩
    rw [slice_floor e hP] at ha
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hℓ2, -⟩ := hP
    have h1 : K1 ‖ys‖ ≤ K1 e.ℓ := K1_anti hℓ2 hℓ
    have h2 : K1 2.493552 ≤ K1 (max e.ℓ u) :=
      K1_anti (le_trans hℓ2 (le_max_left _ _)) (max_le (by linarith) (by linarith))
    rw [lossL_δbar, lossL_slice] at ha
    unfold Close2624 at hCl
    linarith [K1_2493_gt]
  · -- `p > 2.493552`: Lemma 6.7 (b)
    have hb := onepole_b hstab y ys hsep hsep' hy hp
    have h1 : K1 ‖ys‖ ≤ K1 2.493552 := K1_anti (by norm_num) hgt.le
    linarith [lossL_Sstar_gt]

end D4Packing.CasePairs
