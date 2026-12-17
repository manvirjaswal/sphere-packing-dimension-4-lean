/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cells.Flags.Defs

/-!
# The sets of Lemma 2.7 are faces

The part of Lemma 2.2 (a)–(c) that Lemma 2.7 needs, proved directly: sites at mutual distances at
least `2` on a sphere of radius less than `√2` are affinely independent, and the foot of the
sphere's center on their affine span is a circumcenter at squared distance less than `2`; so the
sets of Theorem 2.4 and Lemma 2.7 are faces in the sense of Lemma 2.6.
-/

namespace D4Packing.CellBounds.DeletionLaw

open Matrix Finset Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Lemma 2.2 (b): sites at mutual distances at least `2` on a sphere of squared radius less than
`2` are affinely independent. (Proved through `M`: with `a = |c|` entrywise, `aᵗMa ≤ cᵗMc` since
`Δ ≥ 0`, while `2aᵗMa ≥ (2 − r²)(Σ a)²` and `cᵗMc = 0` for an affine relation `c`.) -/
theorem indep_of_sphere {v : ι → V4} {o : V4} {ρ : ℝ} (hsep : ∀ i j, i ≠ j → 2 ≤ dist (v i) (v j))
    (hρ : ρ < 2) (hd : ∀ i, ‖v i - o‖ ^ 2 = ρ) : AffineIndependent ℝ v := by
  rw [affineIndependent_iff_of_fintype]
  intro c hc0 hw
  have hvec : ∑ i, c i • (v i - o) = 0 := by
    rw [univ.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero c v hc0 o,
      univ.weightedVSubOfPoint_apply] at hw
    simpa [vsub_eq_sub] using hw
  have hqc := quad_M hd c
  rw [hc0, hvec] at hqc
  have hc : c ⬝ᵥ (Mmat v *ᵥ c) = 0 := by
    simp at hqc
    exact hqc
  set a : ι → ℝ := fun i => |c i| with ha
  have hqa := quad_M hd a
  have hle : a ⬝ᵥ (Mmat v *ᵥ a) ≤ c ⬝ᵥ (Mmat v *ᵥ c) := by
    simp only [dotProduct, mulVec, mul_sum]
    apply sum_le_sum; intro i _; apply sum_le_sum; intro j _
    by_cases hij : i = j
    · subst hij
      have h1 : a i * a i = c i * c i := abs_mul_abs_self (c i)
      have h2 : a i * (Mmat v i i * a i) = c i * (Mmat v i i * c i) := by
        linear_combination Mmat v i i * h1
      exact h2.le
    · have hM : Mmat v i j ≤ 0 := by
        rw [Mmat_apply, ite_eq_right hij, zero_sub, neg_nonpos]; exact D0_nonneg hsep i j
      have h1 : c i * c j ≤ a i * a j := by
        calc c i * c j ≤ |c i * c j| := le_abs_self _
          _ = a i * a j := abs_mul _ _
      nlinarith [mul_nonneg (neg_nonneg.mpr hM) (sub_nonneg.mpr h1)]
  have hsum : ∑ i, a i = 0 := by
    have h1 : (2 - ρ) * (∑ i, a i) ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg ‖∑ i, a i • (v i - o)‖]
    have h2 : (∑ i, a i) ^ 2 ≤ 0 := by
      by_contra h; rw [not_le] at h
      have : 0 < (2 - ρ) * (∑ i, a i) ^ 2 := mul_pos (by linarith) h
      linarith
    exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h2 (sq_nonneg _))
  intro i
  have h := (sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (c i))).mp hsum i (mem_univ i)
  exact abs_eq_zero.mp h

open EuclideanGeometry in
/-- The sets `S` of Theorem 2.4 and Lemma 2.7 are faces in the sense of Lemma 2.6. -/
theorem face_of_smallSet {ι : Type} [Fintype ι] [DecidableEq ι] {X : Set V4} {v : ι → V4}
    (hS : SmallSet X v) : ∃ q s, Face v q s := by
  obtain ⟨o, r, hr, hd⟩ := hS.small
  have h0 : 0 < Fintype.card ι := by have := hS.card2; omega
  obtain ⟨i0⟩ := Fintype.card_pos_iff.mp h0
  have hr0 : 0 ≤ r := by rw [← hd i0]; exact dist_nonneg
  have hr2 : r ^ 2 < 2 := by
    have h : r ^ 2 < √2 ^ 2 := by gcongr
    rwa [Real.sq_sqrt (by norm_num)] at h
  have hsep : ∀ i j, i ≠ j → 2 ≤ dist (v i) (v j) := fun i j hij =>
    hS.packing (v i) (hS.mem i) (v j) (hS.mem j) (fun e => hij (hS.inj e))
  have hind : AffineIndependent ℝ v :=
    indep_of_sphere hsep hr2 (fun i => by rw [← dist_eq_norm, hd i])
  have : Nonempty (affineSpan ℝ (Set.range v)) := ⟨⟨v i0, subset_affineSpan ℝ _ ⟨i0, rfl⟩⟩⟩
  obtain ⟨q, hq⟩ : ∃ q : V4,
      q = (EuclideanGeometry.orthogonalProjection (affineSpan ℝ (Set.range v)) o : V4) := ⟨_, rfl⟩
  refine ⟨q, r ^ 2 - dist o q ^ 2, hsep, hind, ?_, ?_, ?_⟩
  · rw [hq]; exact EuclideanGeometry.orthogonalProjection_mem o
  · intro j
    have hj : v j ∈ affineSpan ℝ (Set.range v) := subset_affineSpan ℝ _ ⟨j, rfl⟩
    have h := dist_sq_eq_dist_orthogonalProjection_sq_add_dist_orthogonalProjection_sq o hj
    rw [← hq, hd j] at h
    rw [← dist_eq_norm]
    nlinarith
  · nlinarith [sq_nonneg (dist o q)]

end D4Packing.CellBounds.DeletionLaw
