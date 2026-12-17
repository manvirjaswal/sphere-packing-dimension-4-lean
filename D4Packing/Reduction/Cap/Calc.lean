/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import D4Packing.StatementDefs
import D4Packing.Reduction.Cap.Poly

/-!
# Consequences of facts (ii) and (iii) in the proof of Lemma 3.2

On `J = [606/1000, 1]`, `g_M` is nondecreasing (`gM_mono`, from fact (ii)), and
`g_M(y) ≤ g_M(x) + g_M′(x)(y − x) + 80(y − x)²` for `x, y ∈ J` (`gM_taylor`, from fact (iii)).
These are the bounds behind the tests (V) and (D) of the branch and bound.
-/

namespace D4Packing.CapLemma

open Set

/-- The interval `[606/1000, 1]` of facts (ii) and (iii). -/
abbrev J : Set ℝ := Icc (606 / 1000) 1

theorem gM_mono {a b : ℝ} (ha : 606 / 1000 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    gM a ≤ gM b := by
  have hmono : MonotoneOn gM J := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact (fun x _ => (hasDerivAt_gM x).continuousAt.continuousWithinAt)
    · exact (fun x _ => (hasDerivAt_gM x).differentiableAt.differentiableWithinAt)
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hasDerivAt_gM x).deriv]
      exact fact_ii x hx.1.le hx.2.le
  exact hmono ⟨ha, by linarith⟩ ⟨by linarith, hb⟩ hab

/-- `160 t − g_M′(t)` is nondecreasing on `[606/1000, 1]`, by fact (iii). -/
theorem psi_mono : MonotoneOn (fun t => 160 * t - gM1 t) J := by
  have hd : ∀ x, HasDerivAt (fun t => 160 * t - gM1 t) (160 - gM2 x) x := by
    intro x
    have := ((hasDerivAt_id x).const_mul (160 : ℝ)).sub (hasDerivAt_gM1 x)
    convert this using 1
    · funext w; simp only [Pi.sub_apply, id]
    · ring
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact (fun x _ => (hd x).continuousAt.continuousWithinAt)
  · exact (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    have := fact_iii x hx.1.le hx.2.le
    linarith

/-- The quadratic bound used in test (D), from fact (iii). -/
theorem gM_taylor {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) :
    gM y ≤ gM x + gM1 x * (y - x) + 80 * (y - x) ^ 2 := by
  set φ : ℝ → ℝ := fun z => gM x + gM1 x * (z - x) + 80 * (z - x) ^ 2 - gM z with hφ
  have hd : ∀ z, HasDerivAt φ (gM1 x + 160 * (z - x) - gM1 z) z := by
    intro z
    have h1 := ((hasDerivAt_id z).sub_const x).const_mul (gM1 x)
    have h2 := (((hasDerivAt_id z).sub_const x).pow 2).const_mul (80 : ℝ)
    have := ((h1.const_add (gM x)).add h2).sub (hasDerivAt_gM z)
    convert this using 1
    · funext w; simp only [hφ, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id]
    · simp only [id]; push_cast; ring
  have hφx : φ x = 0 := by simp [hφ]
  have key : 0 ≤ φ y := by
    rcases le_total x y with hxy | hxy
    · have hm : MonotoneOn φ (Icc x 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · exact (fun z _ => (hd z).continuousAt.continuousWithinAt)
        · exact (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
        · intro z hz
          rw [interior_Icc] at hz
          rw [(hd z).deriv]
          have := psi_mono hx ⟨by linarith [hx.1, hz.1], hz.2.le⟩ hz.1.le
          simp only at this; linarith
      have := hm ⟨le_refl x, hx.2⟩ ⟨hxy, hy.2⟩ hxy
      linarith
    · have hm : AntitoneOn φ (Icc (606 / 1000) x) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        · exact (fun z _ => (hd z).continuousAt.continuousWithinAt)
        · exact (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
        · intro z hz
          rw [interior_Icc] at hz
          rw [(hd z).deriv]
          have := psi_mono ⟨hz.1.le, by linarith [hx.2, hz.2]⟩ hx hz.2.le
          simp only at this; linarith
      have := hm ⟨hy.1, hxy⟩ ⟨hx.1, le_refl x⟩ hxy
      linarith
  simp only [hφ] at key
  linarith

end D4Packing.CapLemma
