/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Common

/-!
# Lemma 6.11: removing the outer point of largest norm

Lemma 6.11 (`lem_removal`), for the sets of `N` inner and `m` outer points of Section 6 (`InOut`),
and the same argument for any two families of sets (`removal_core`).
-/

namespace D4Packing.Cases

open D4Packing.PackingBounds Real Finset

/-- A set of `N` inner and `m` outer points in the setting of Section 6: a finite set of points of
`ℝ⁴` with norms in `[2, ζ)` and mutual distances at least `2`, of which `N` have norm at most `ρ`
and `m` have norm greater than `ρ`. -/
def InOut (N m : ℕ) (Y : Finset E4) : Prop :=
  (∀ y ∈ Y, 2 ≤ ‖y‖ ∧ ‖y‖ < ζ) ∧ SepSet 2 Y ∧ (Y.filter (fun y => ‖y‖ ≤ ρ)).card = N ∧
    (Y.filter (fun y => ρ < ‖y‖)).card = m

/-- The argument of Lemma 6.11 for any two families of sets: if every set of the second family whose
largest norm exceeds `R` becomes a set of the first family when its point of largest norm is
omitted, then the two bounds and `K₁(R) ≤ η_{m−1} − η_m` give the bound on the second family. -/
theorem removal_core (P Q : Finset E4 → Prop) (η₁ η₂ R : ℝ) (hR2 : 2 ≤ R)
    (H1 : ∀ Y, P Y → ∑ y ∈ Y, K1 ‖y‖ < 24 - η₁)
    (H2 : ∀ Y, Q Y → (∀ y ∈ Y, ρ < ‖y‖ → ‖y‖ ≤ R) → ∑ y ∈ Y, K1 ‖y‖ < 24 - η₂)
    (H3 : K1 R ≤ η₁ - η₂)
    (hQP : ∀ Y y₀, Q Y → y₀ ∈ Y → ρ < ‖y₀‖ → R < ‖y₀‖ → (∀ y ∈ Y, ‖y‖ ≤ ‖y₀‖) → P (Y.erase y₀)) :
    ∀ Y, Q Y → ∑ y ∈ Y, K1 ‖y‖ < 24 - η₂ := by
  intro Y hQ
  by_cases hall : ∀ y ∈ Y, ρ < ‖y‖ → ‖y‖ ≤ R
  · exact H2 Y hQ hall
  push_neg at hall
  obtain ⟨y₁, hy₁, hy₁ρ, hy₁R⟩ := hall
  obtain ⟨y₀, hy₀, hmax⟩ := Finset.exists_max_image Y (fun y => ‖y‖) ⟨y₁, hy₁⟩
  have h0R : R < ‖y₀‖ := lt_of_lt_of_le hy₁R (hmax y₁ hy₁)
  have hP := H1 _ (hQP Y y₀ hQ hy₀ (lt_of_lt_of_le hy₁ρ (hmax y₁ hy₁)) h0R hmax)
  have hK : K1 ‖y₀‖ ≤ K1 R := K1_antitoneOn (Set.mem_Ici.2 hR2) (Set.mem_Ici.2 (by linarith)) h0R.le
  rw [← Finset.add_sum_erase Y _ hy₀]
  linarith

/-- **Lemma 6.11.** Let `m ≥ 1`, `η_{m−1}, η_m > 0` and `R ≤ 2.572730`. Suppose that every set of
`N` inner and `m − 1` outer points has `Σ K₁ < 24 − η_{m−1}`, that every set of `N` inner and `m`
outer points with all outer norms at most `R` has `Σ K₁ < 24 − η_m`, and that
`K₁(R) ≤ η_{m−1} − η_m`. Then every set of `N` inner and `m` outer points has `Σ K₁ < 24 − η_m`.
(Here `η₁` is `η_{m−1}` and `η₂` is `η_m`; Lean asks `R ≥ 2`, where `K₁` is defined, and does not
need `m ≥ 1`, `η > 0` or `R ≤ 2.572730`.) -/
theorem lem_removal (N m : ℕ) (η₁ η₂ R : ℝ) (_hη₁ : 0 < η₁) (_hη₂ : 0 < η₂) (_hR : R ≤ 2.572730)
    (hR2 : 2 ≤ R)
    (H1 : ∀ Y, InOut N (m - 1) Y → ∑ y ∈ Y, K1 ‖y‖ < 24 - η₁)
    (H2 : ∀ Y, InOut N m Y → (∀ y ∈ Y, ρ < ‖y‖ → ‖y‖ ≤ R) → ∑ y ∈ Y, K1 ‖y‖ < 24 - η₂)
    (H3 : K1 R ≤ η₁ - η₂) :
    ∀ Y, InOut N m Y → ∑ y ∈ Y, K1 ‖y‖ < 24 - η₂ := by
  refine removal_core (InOut N (m - 1)) (InOut N m) η₁ η₂ R hR2 H1 H2 H3 ?_
  intro Y y₀ hQ hy₀ hy₀out _ _
  obtain ⟨hn, hs, hin, hout⟩ := hQ
  refine ⟨fun y hy => hn y (Finset.mem_of_mem_erase hy), fun z hz w hw hzw =>
    hs z (Finset.mem_of_mem_erase hz) w (Finset.mem_of_mem_erase hw) hzw, ?_, ?_⟩
  · rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
    · exact hin
    · simp only [Finset.mem_filter, not_and, not_le]; intro _; exact hy₀out
  · rw [Finset.filter_erase, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hy₀, hy₀out⟩), hout]

end D4Packing.Cases
