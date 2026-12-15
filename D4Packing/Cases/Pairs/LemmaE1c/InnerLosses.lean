/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.Pair3121
import Mathlib.Analysis.Convex.KreinMilman

/-!
# Lemma E.1 (c): the inner losses and the extreme points

The bound on the inner losses in the proof of Lemma E.1 (c), "as in the proof of Lemma 6.7"
(`inner_loss`), and the least value of a concave function on a compact convex set at an extreme
point (`concave_gt_of_extreme`, by the Krein–Milman theorem).
-/

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

/-- The inner losses in the proof of Lemma E.1 (c): for `n ≥ 1` numbers `s_i ∈ [2, 2.11525]` with
`X = Σ (s_i − 2)` there is `j ≤ n − 1` with `j δ̄ ≤ X ≤ (j + 1) δ̄` (`δ̄ = 0.11525`) and
`Σ (1 − K₁(s_i)) ≥ j(1 − K₁(2.11525)) + 1 − K₁(2 + X − j δ̄)`. -/
theorem inner_loss {n : ℕ} (hn : 1 ≤ n) (s : Fin n → ℝ) (hs : ∀ i, 2 ≤ s i ∧ s i ≤ 2.11525) :
    ∃ j : ℕ, j + 1 ≤ n ∧ (j : ℝ) * 0.11525 ≤ ∑ i, (s i - 2) ∧ ∑ i,
        (s i - 2) ≤ ((j : ℝ) + 1) * 0.11525 ∧
      (j : ℝ) * (1 - K1 2.11525) + (1 - K1 (2 + (∑ i, (s i - 2) - j * 0.11525))) ≤ ∑ i,
          (1 - K1 (s i)) := by
  set X := ∑ i, (s i - 2) with hX
  have hX0 : 0 ≤ X := sum_nonneg fun i _ => by linarith [(hs i).1]
  have hl0 : ∀ i, 0 ≤ 1 - K1 (s i) := fun i => by linarith [K1_le_one (hs i).1]
  rcases hX0.lt_or_eq with hXp | hXz
  swap
  · refine ⟨0, by omega, by simp [← hXz], by rw [← hXz]; norm_num, ?_⟩
    rw [← hXz]; simp only [CharP.cast_eq_zero, zero_mul, add_zero, K1_two, sub_self, zero_add]
    exact sum_nonneg fun i _ => hl0 i
  have hL : 1 ≤ ∑ i : Fin n, (s i - (fun _ : Unit => (2 : ℝ)) ((fun _ => ()) i)) /
      (fun _ : Unit => X) ((fun _ => ()) i) := by
    simp only; rw [← sum_div, le_div_iff₀ hXp]; linarith
  obtain ⟨t', ht', hle⟩ := finite_apply s (fun _ : Fin n => ()) (fun _ => (2 : ℝ))
    (fun _ => (2.11525 : ℝ)) (fun _ => X) K1 (fun _ => hXp) (fun _ => by norm_num) (fun i => hs i)
    (fun _ => K1_convexOn.subset (fun x hx => Set.mem_Ici.mpr hx.1) (convex_Icc _ _))
    (fun _ => K1_antitoneOn.mono (fun x hx => Set.mem_Ici.mpr hx.1))
        (fun _ => K1_continuous.continuousOn) hL
  set c : Unit → ℝ := fun _ => (2.11525 - 2) / X with hc
  set W : Unit → ℝ → ℝ := fun _ t => K1 (2 + X * t) with hW
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i0, hi0⟩ := vert_split _ _ t' ht'
  have hcne : ∀ r, c r ≠ 0 := fun r => by simp only [hc]; exact div_ne_zero (by norm_num) hXp.ne'
  obtain ⟨hsumt, hsumW⟩ := vertex_counts (fun _ : Fin n => ()) c hcne W t' i0 hi0
  have hbox := ht'.1 i0
  have hsum1 := ht'.2.1
  rw [← add_sum_erase univ t' (mem_univ i0), hsumt, Fintype.univ_unit, sum_singleton] at hsum1
  have hval : ∑ i, K1 ((fun _ : Unit => (2 : ℝ)) ((fun _ : Fin n => ()) i) +
      (fun _ : Unit => X) ((fun _ : Fin n => ()) i) * t' i) =
      W () (t' i0) + ∑ i ∈ univ.erase i0, W ((fun _ : Fin n => ()) i) (t' i) :=
    (add_sum_erase univ _ (mem_univ i0)).symm
  rw [hval, hsumW, Fintype.univ_unit, sum_singleton] at hle
  set K := ((univ.erase i0).filter (fun i : Fin n => () = () ∧ t' i = c ())).card with hKdef
  have hKle : K ≤ n - 1 := by
    have := card_le_card (filter_subset (fun i : Fin n => () = () ∧ t' i = c ()) (univ.erase i0))
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
    exact this
  have hM : (((univ.erase i0).filter (fun _ : Fin n => () = ())).card : ℝ) = (n : ℝ) - 1 := by
    rw [filter_true_of_mem (fun _ _ => rfl), card_erase_of_mem (mem_univ _), card_univ,
        Fintype.card_fin,
      Nat.cast_sub hn]; simp
  rw [hM] at hle
  have hcv : c () = 0.11525 / X := by simp only [hc]; norm_num
  rw [hcv] at hsum1 hle
  have hb1 : t' i0 ≤ 0.11525 / X := by
    have h := hbox.2; simp only at h; rw [show (2.11525 : ℝ) - 2 = 0.11525 by norm_num] at h;
        exact h
  have hb0 : 0 ≤ t' i0 := hbox.1
  have e1 : (K : ℝ) * 0.11525 ≤ X := by
    have h4 : (K : ℝ) * 0.11525 / X ≤ 1 := by rw [mul_div_assoc]; linarith
    rwa [div_le_one hXp] at h4
  have e2 : X ≤ ((K : ℝ) + 1) * 0.11525 := by
    have h3 : 1 ≤ ((K : ℝ) + 1) * (0.11525 / X) := by linarith
    rw [← mul_div_assoc, le_div_iff₀ hXp] at h3; linarith
  refine ⟨K, by omega, e1, e2, ?_⟩
  have ht0 : t' i0 = 1 - (K : ℝ) * (0.11525 / X) := by linarith
  simp only [hW] at hle
  have e3 : X * t' i0 = X - (K : ℝ) * 0.11525 := by rw [ht0]; field_simp
  have e4 : 2 + X * (0.11525 / X) = (2.11525 : ℝ) := by field_simp; norm_num
  rw [e3, e4, mul_zero, add_zero, K1_two] at hle
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hKn : (K : ℝ) ≤ (n : ℝ) - 1 := by
    have : (K : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hKle
    rwa [Nat.cast_sub hn, Nat.cast_one] at this
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  nlinarith

/-- A concave function on a compact convex set takes its least value at an extreme point, so if it
exceeds `c` at every extreme point, it exceeds `c` everywhere. -/
theorem concave_gt_of_extreme {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}
    (hP : IsCompact P) {F : E → ℝ}
    (hF : ∀ x ∈ P, ∀ y ∈ P, ∀ a b : ℝ,
        0 < a → 0 < b → a + b = 1 → a * F x + b * F y ≤ F (a • x + b • y)) (hc : ContinuousOn F P)
        {c : ℝ}
    (hE : ∀ x ∈ P.extremePoints ℝ, c < F x) : ∀ x ∈ P, c < F x := by
  intro x hx
  obtain ⟨x0, hx0, hmin⟩ := hP.exists_isMinOn ⟨x, hx⟩ hc
  set S := P ∩ F ⁻¹' {F x0} with hS
  have hSc : IsCompact S := hP.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed hP.isClosed isClosed_singleton) Set.inter_subset_left
  have hSne : S.Nonempty := ⟨x0, hx0, rfl⟩
  have hext : IsExtreme ℝ P S := by
    refine ⟨Set.inter_subset_left, fun x₁ hx₁ x₂ hx₂ z hz hseg => ?_⟩
    have hzS : z ∈ S := hz
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
    have h1 : F x0 ≤ F x₁ := hmin hx₁
    have h2 : F x0 ≤ F x₂ := hmin hx₂
    have hconc := hF x₁ hx₁ x₂ hx₂ a b ha hb hab
    have hz' : F (a • x₁ + b • x₂) = F x0 := hzS.2
    rw [hz'] at hconc
    have hs0 : a * F x0 + b * F x0 = F x0 := by rw [← add_mul, hab, one_mul]
    have k2 := mul_nonneg hb.le (sub_nonneg.2 h2)
    have e1 : F x₁ = F x0 := by
      refine le_antisymm ?_ h1
      by_contra hlt
      push Not at hlt
      have := mul_pos ha (sub_pos.2 hlt)
      linarith
    exact ⟨hx₁, e1⟩
  obtain ⟨e, he⟩ := hSc.extremePoints_nonempty hSne
  have heP : e ∈ P.extremePoints ℝ := hext.extremePoints_subset_extremePoints he
  have hFe : F e = F x0 := (extremePoints_subset he).2
  have h3 : F x0 ≤ F x := hmin hx
  have := hE e heP
  linarith

end D4Packing.CasePairs
