/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.Chord

/-!
# The closing through Lemma 4.2 for any classes

For any classes and windows, with `ū_r = min{1, A_r}` (`hmin`): if a certificate excludes the system
of Lemma 4.2 (`ChordCheck`), then `Σ K₁ < 24 − σ` (`close_gen`).
-/

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

/-- The mark bounds `ū_r = min{1, A_r}`, the least that Lemma 4.2 allows. -/
noncomputable def hmin {κ : Type} {n : ℕ} (cls : Fin n → κ) (a v : κ → ℝ) (σ : ℝ) (r : κ) : ℝ :=
  min 1 (chordA a v (chordT cls a σ) r)

/-- The system (𝒮) of Lemma 4.2 with classes `cls`, windows `[a_r, v_r]`, `σ` and
`ū_r = min{1, A_r}` has no solution (what Theorem 4.5 gives from a certificate). -/
def ChordCheck {κ : Type} {n : ℕ} (cls : Fin n → κ) (a v : κ → ℝ) (σ : ℝ) : Prop :=
  ¬ ChordSolvable cls a v (hmin cls a v σ) σ

/-- The function on two classes with values `x`, `y`. -/
noncomputable def f2 (x y : ℝ) : Fin 2 → ℝ := fun r => if r = 0 then x else y
/-- The function on three classes with values `x`, `y`, `z`. -/
noncomputable def f3 (x y z : ℝ) : Fin 3 → ℝ := fun r => if r = 0 then x else if r = 1 then y else z

theorem K1_lt_of_lt {s t : ℝ} (hs : 2 ≤ s) (hst : s < t) (ht : t ≤ 2.572729) : K1 t < K1 s :=
  K1_strictAntiOn ⟨hs, by linarith [ζ_bounds.1]⟩ ⟨by linarith, by linarith [ζ_bounds.1]⟩ hst

/-- The closing through Lemma 4.2: if the points lie in their windows, `K₁` drops strictly across
each window, `T > 0`, and the first `k` points have `T ≤ k (K₁(a_r) − K₁(v_r))` (so that
`Σ_r n_r ū_r ≥ 1`), then `ChordCheck` gives `Σ K₁ < 24 − σ`. -/
theorem close_gen (H : LemChord) {n : ℕ} (y : Fin n → E4) {κ : Type} (cls : Fin n → κ) (a v : κ → ℝ)
    (σ : ℝ)
    (hnorm : ∀ i, 2 ≤ ‖y i‖) (hsep : Sep 2 y)
    (hwin : ∀ i, a (cls i) ≤ ‖y i‖ ∧ ‖y i‖ ≤ v (cls i))
    (hwin2 : ∀ i, 2 ≤ a (cls i) ∧ v (cls i) ≤ 2.64)
    (hK : ∀ i, K1 (v (cls i)) < K1 (a (cls i)))
    (hσ : 0 ≤ σ) (hT : 0 < chordT cls a σ) (k : ℕ) (hk0 : 0 < k) (hkn : k ≤ n)
    (hlow : ∀ i : Fin n, i.val < k → chordT cls a σ ≤ k * (K1 (a (cls i)) - K1 (v (cls i))))
    (C : ChordCheck cls a v σ) : ∑ i, K1 ‖y i‖ < 24 - σ := by
  by_contra hc
  push Not at hc
  have hA0 : ∀ i, 0 ≤ hmin cls a v σ (cls i) := fun i => by
    unfold hmin chordA; exact le_min zero_le_one (div_nonneg (by linarith [hK i]) hT.le)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hA1 : ∀ i : Fin n, i.val < k → 1 / (k : ℝ) ≤ hmin cls a v σ (cls i) := by
    intro i hi
    unfold hmin
    refine le_min ?_ ?_
    · rw [div_le_one hkR]; exact_mod_cast hk0
    · unfold chordA; rw [div_le_div_iff₀ hkR hT]; nlinarith [hlow i hi]
  have hnh : 1 ≤ ∑ i, hmin cls a v σ (cls i) := by
    have h1 : ∑ i ∈ univ.filter (fun i : Fin n => i.val < k), hmin cls a v σ (cls i) ≤
        ∑ i, hmin cls a v σ (cls i) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => hA0 i)
    have h2 : ∑ i ∈ univ.filter (fun i : Fin n => i.val < k), (1 / (k : ℝ)) ≤
        ∑ i ∈ univ.filter (fun i : Fin n => i.val < k), hmin cls a v σ (cls i) :=
      sum_le_sum (fun i hi => hA1 i (by simpa using hi))
    rw [sum_const, card_filter_val_lt hkn, nsmul_eq_mul] at h2
    have : (k : ℝ) * (1 / k) = 1 := by field_simp
    linarith
  exact C (chordSolvable_of H y cls a v (hmin cls a v σ) σ hnorm hsep hwin hwin2
      (fun i => Or.inl (hK i)) hσ
    hT (fun i => ⟨le_rfl, min_le_left _ _⟩) hc hnh)

end D4Packing.CasePairs
