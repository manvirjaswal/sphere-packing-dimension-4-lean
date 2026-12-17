/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Rigidity.Inputs
import D4Packing.Rigidity.CaptureHypothesis

/-!
# Codes near the 24-cell: Lemma 5.4 and Theorem 5.1

The contact estimate of Lemma 5.4 (`lem_contact`, and `lem_contact_sq` without square roots), and
Theorem 5.1: for `0 ≤ ε ≤ 3/2000`, every `(4,24,1/2 + ε)` code has labeling distance at most `27ε`
(`thm_near24`, with Propositions 5.2 and 5.3 as hypotheses). `ThmNear24` is that statement as a
proposition, and `thm_near24_matrix` gives the labeling and the orthogonal matrix. Sums over the
edges are taken over ordered adjacent pairs (`edgeSum`), so each edge is counted twice.
-/

open Matrix Finset

namespace D4Packing.Rigidity

/-! ### The contact estimate -/

/-- Lemma 5.4 with (5.1) squared, as in `contact_estimate_core`: for a labeling `σ` attaining
`d = d(W)` (`hσ`), `d²(1 − d²/4) ≤ (A + B)²` whenever `A ≥ √6 ‖h‖` and `B ≥ √(45/7) d²`, both
given squared. Here `h_ij = (x_ij − 1/2)₊` on the pairs that `σ` sends to adjacent roots, written
with the indices of the roots: `x_ij` is `w (σ.symm i) ⬝ᵥ w (σ.symm j)`. -/
theorem lem_contact_sq (w : Fin 24 → Fin 4 → ℝ) (hw : ∀ i, w i ⬝ᵥ w i = 1)
    (σ : Equiv.Perm (Fin 24)) (hσ : dsq w = tsig w σ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAe : 3 * edgeSum (fun i j => (max (w (σ.symm i) ⬝ᵥ w (σ.symm j) - 1 / 2) 0) ^ 2) ≤ A ^ 2)
    (hBd : 45 / 7 * dsq w ^ 2 ≤ B ^ 2) : dsq w * (1 - dsq w / 4) ≤ (A + B) ^ 2 := by
  obtain ⟨Q, hQ, hbest, hsym⟩ := exists_best w σ
  have hQ' : Qᵀ * Q = 1 := by
    have h := hQ
    rw [mem_orthogonalGroup_iff'] at h
    exact h
  have hQT : ∀ x y : Fin 4 → ℝ, (Qᵀ *ᵥ x) ⬝ᵥ (Qᵀ *ᵥ y) = x ⬝ᵥ y := orthT_dot Q hQ
  -- relabel and rotate: w'_j = Qᵗ w_{σ⁻¹(j)}
  set w' : Fin 24 → Fin 4 → ℝ := fun j => Qᵀ *ᵥ w (σ.symm j) with hw'
  have hunit : ∀ j, w' j ⬝ᵥ w' j = 1 := fun j => (hQT _ _).trans (hw _)
  have hdots : ∀ i j, w' i ⬝ᵥ w' j = w (σ.symm i) ⬝ᵥ w (σ.symm j) := fun i j => hQT _ _
  have hrot : ∀ a b : Fin 4, ∑ i, (u i b * w' i a - u i a * w' i b) = 0 := by
    intro a b
    have h1 : ∀ a b, (Qᵀ * Nmat w σ) a b = ∑ j, w' j a * u j b := by
      intro a b
      rw [← Equiv.sum_comp σ (fun j => w' j a * u j b)]
      simp only [hw', Equiv.symm_apply_apply, Matrix.mul_apply, transpose_apply, Nmat, mulVec,
        dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by ring
    have h2 := congrFun (congrFun hsym a) b
    rw [transpose_apply, h1, h1] at h2
    have e1 : ∑ j, (u j b * w' j a - u j a * w' j b)
        = ∑ j, w' j a * u j b - ∑ j, w' j b * u j a := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1, h2]
    ring
  have herr : ∑ j, (w' j - u j) ⬝ᵥ (w' j - u j) = dsq w := by
    have h1 : ∀ i, (Qᵀ *ᵥ w i - u (σ i)) ⬝ᵥ (Qᵀ *ᵥ w i - u (σ i))
        = (w i - Q *ᵥ u (σ i)) ⬝ᵥ (w i - Q *ᵥ u (σ i)) := by
      intro i
      have hu : u (σ i) = Qᵀ *ᵥ (Q *ᵥ u (σ i)) := by rw [mulVec_mulVec, hQ', one_mulVec]
      calc (Qᵀ *ᵥ w i - u (σ i)) ⬝ᵥ (Qᵀ *ᵥ w i - u (σ i))
          = (Qᵀ *ᵥ (w i - Q *ᵥ u (σ i))) ⬝ᵥ (Qᵀ *ᵥ (w i - Q *ᵥ u (σ i))) := by
            rw [mulVec_sub, ← hu]
        _ = _ := hQT _ _
    rw [hσ, hbest, ← Equiv.sum_comp σ (fun j => (w' j - u j) ⬝ᵥ (w' j - u j))]
    unfold labErr
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hw', Equiv.symm_apply_apply]
    exact h1 i
  have key := contact_estimate_core w' hunit hrot A B hA hB
    (by simpa only [hdots] using hAe) (by rw [herr]; exact hBd)
  rw [herr] at key
  exact key

/-- **Lemma 5.4.** Let `W` be 24 unit vectors of `ℝ⁴` with `d = d(W) ≤ 2`, and `σ` a labeling
attaining `d`. Then `d √(1 − d²/4) ≤ √6 (‖(x − 1/2)₊‖ + √(15/14) d²)`, the norm taken over the 96
pairs `{i, j}` for which `u_{σ(i)}` and `u_{σ(j)}` are adjacent. (Here `d` is `labDist w`, `hσ`
says that `σ` attains it, the pairs are indexed by the roots, so that `x_ij` is
`w (σ.symm i) ⬝ᵥ w (σ.symm j)`, and the squared norm is half the sum over ordered adjacent pairs.
The hypothesis `d ≤ 2` is not needed: for `d > 2` the square root on the left is `0` in Lean.) -/
theorem lem_contact (w : Fin 24 → Fin 4 → ℝ) (hw : ∀ i, w i ⬝ᵥ w i = 1)
    (σ : Equiv.Perm (Fin 24)) (hσ : dsq w = tsig w σ) :
    labDist w * Real.sqrt (1 - labDist w ^ 2 / 4) ≤
      Real.sqrt 6 * (Real.sqrt (edgeSum (fun i j =>
        (max (w (σ.symm i) ⬝ᵥ w (σ.symm j) - 1 / 2) 0) ^ 2) / 2) +
        Real.sqrt (15 / 14) * labDist w ^ 2) := by
  have h := lem_contact_sq w hw σ hσ
  have hds : labDist w ^ 2 = dsq w := by rw [labDist, Real.sq_sqrt (dsq_nonneg w)]
  have hD0 := dsq_nonneg w
  have hH0 : 0 ≤ edgeSum (fun i j => (max (w (σ.symm i) ⬝ᵥ w (σ.symm j) - 1 / 2) 0) ^ 2) := by
    unfold edgeSum
    refine Finset.sum_nonneg fun e _ => ?_
    split_ifs
    · exact sq_nonneg _
    · exact le_refl _
  set H : ℝ := edgeSum (fun i j => (max (w (σ.symm i) ⬝ᵥ w (σ.symm j) - 1 / 2) 0) ^ 2) with hH
  have hA2 : (Real.sqrt 6 * Real.sqrt (H / 2)) ^ 2 = 3 * H := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
    ring
  have hB2 : (Real.sqrt 6 * (Real.sqrt (15 / 14) * dsq w)) ^ 2 = 45 / 7 * dsq w ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    ring
  have hAB0 : 0 ≤ Real.sqrt 6 * Real.sqrt (H / 2) +
      Real.sqrt 6 * (Real.sqrt (15 / 14) * dsq w) := by positivity
  have key := h (Real.sqrt 6 * Real.sqrt (H / 2)) (Real.sqrt 6 * (Real.sqrt (15 / 14) * dsq w))
    (by positivity) (by positivity) hA2.ge hB2.ge
  rw [hds, mul_add]
  rcases lt_or_ge (1 - dsq w / 4) 0 with hneg | hpos
  · rw [Real.sqrt_eq_zero_of_nonpos hneg.le, mul_zero]
    exact hAB0
  · rw [labDist, ← Real.sqrt_mul hD0]
    exact Real.sqrt_le_iff.mpr ⟨hAB0, key⟩

/-! ### Theorem 5.1 -/

/-- **Theorem 5.1.** Let `0 ≤ ε ≤ 3/2000`. Every `(4, 24, 1/2 + ε)` code has labeling distance at
most `27ε`. (This is the second of the three statements of the theorem; the first, with the
labeling and the matrix, is `thm_near24_matrix`, and the last, at cap `1/2`, is
`D4Packing.ContactFrames.cap_half_matrix`. A `(4, 24, a)` code is a family `w` of 24 unit vectors
of `ℝ⁴` with `w i ⬝ᵥ w j ≤ a` for `i ≠ j`, and the labeling distance is `labDist`.) -/
def ThmNear24 : Prop :=
  ∀ (ε : ℝ) (w : Fin 24 → Fin 4 → ℝ), 0 ≤ ε → ε ≤ 3 / 2000 → (∀ i, w i ⬝ᵥ w i = 1) →
    (∀ i j, i ≠ j → w i ⬝ᵥ w j ≤ 1 / 2 + ε) → labDist w ≤ 27 * ε

/-- The one-variable step of the proof of Theorem 5.1. With
`f(d) = d √(1 − d²/4) − √(45/7) d²`, the bounds `f(d) ≤ 24ε ≤ 0.036` and `d² < 0.0598` give
`d < 0.0405`, since `f` is concave and exceeds `0.036` at `0.0405` and at `0.245`; then `f` lies
above its chord `8d/9` on `[0, 0.0405]`, so `d ≤ 27ε`. Here `f(d) ≤ 24ε` is given squared, with
`2.536 > √(45/7)`, and both steps are polynomial inequalities. -/
lemma near24_step (ε d : ℝ) (hε0 : 0 ≤ ε) (hε : ε ≤ 3 / 2000) (hd0 : 0 ≤ d)
    (hd : d ^ 2 < 0.0598)
    (h : d ^ 2 * (1 - d ^ 2 / 4) ≤ (24 * ε + 2.536 * d ^ 2) ^ 2) : d ≤ 27 * ε := by
  have hR0 : 0 ≤ 24 * ε + 2.536 * d ^ 2 := by positivity
  -- first d < 0.0405
  have hsmall : d < 0.0405 := by
    by_contra hcon
    rw [not_lt] at hcon
    have hD1 : (0.0405 : ℝ) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by norm_num) hcon 2
    have hR : (24 * ε + 2.536 * d ^ 2) ^ 2 ≤ (0.036 + 2.536 * d ^ 2) ^ 2 :=
      pow_le_pow_left₀ hR0 (by linarith) 2
    have hprod := mul_nonneg (sub_nonneg.mpr hD1) (sub_nonneg.mpr hd.le)
    nlinarith [hprod, h, hR]
  -- then the chord from 0 to 0.0405
  by_contra hcon
  rw [not_le] at hcon
  have hdpos : 0 < d := lt_of_le_of_lt (by positivity) hcon
  have h1 : 24 * ε + 2.536 * d ^ 2 ≤ d * (8 / 9 + 2.536 * d) := by nlinarith
  have h2 : (24 * ε + 2.536 * d ^ 2) ^ 2 ≤ (d * (8 / 9 + 2.536 * d)) ^ 2 :=
    pow_le_pow_left₀ hR0 h1 2
  have h3 : d ^ 2 * (1 - d ^ 2 / 4) ≤ d ^ 2 * (8 / 9 + 2.536 * d) ^ 2 := by
    rw [mul_pow] at h2
    exact le_trans h h2
  have h4 : 1 - d ^ 2 / 4 ≤ (8 / 9 + 2.536 * d) ^ 2 := le_of_mul_le_mul_left h3 (by positivity)
  have h5 : (8 / 9 + 2.536 * d) ^ 2 ≤ (8 / 9 + 2.536 * 0.0405) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h6 : d ^ 2 ≤ 0.0405 ^ 2 := pow_le_pow_left₀ hd0 hsmall.le 2
  norm_num at h5 h6
  linarith

/-- Theorem 5.1, in the form `ThmNear24`, from Proposition 5.2 (`h52`) and Proposition 5.3
(`h53`), by its proof: Proposition 5.2 gives `d ≤ 3/5`, Proposition 5.3 then `d² < 0.0598`, and
Lemma 5.4 with `‖(x − 1/2)₊‖ ≤ √96 ε` gives `f(d) ≤ 24ε`. -/
theorem thm_near24 (h52 : ThmK5015) (h53 : PropCapture) : ThmNear24 := by
  intro ε w hε0 hε hw hx
  have hd := h52 w hw (fun i j h => (hx i j h).trans (by linarith))
  have hds : labDist w ^ 2 = dsq w := by rw [labDist, Real.sq_sqrt (dsq_nonneg w)]
  have hsq : dsq w ≤ 3 / 4 := by
    have h := pow_le_pow_left₀ (show 0 ≤ labDist w from Real.sqrt_nonneg _) hd 2
    rw [hds] at h
    exact h.trans (by norm_num)
  obtain ⟨σ, hσ⟩ := exists_label w
  have hcapσ : ∀ i j, u (σ i) ⬝ᵥ u (σ j) = 1 / 2 → w i ⬝ᵥ w j ≤ 318 / 625 := by
    intro i j h
    have hij : i ≠ j := by
      rintro rfl
      rw [u_unit] at h
      norm_num at h
    exact (hx i j hij).trans (by linarith)
  have ht : tsig w σ < 0.0598 := h53 w σ hw hcapσ (by rw [← hσ]; exact hsq)
  rw [← hσ] at ht
  -- each of the 96 terms of (x − 1/2)₊ is at most ε, and √6 · √96 = 24
  have hedge : 3 * edgeSum (fun i j => (max (w (σ.symm i) ⬝ᵥ w (σ.symm j) - 1 / 2) 0) ^ 2) ≤
      (24 * ε) ^ 2 := by
    have h1 : ∀ i j, adjZ i j →
        (max (w (σ.symm i) ⬝ᵥ w (σ.symm j) - 1 / 2) 0) ^ 2 ≤ ε ^ 2 := by
      intro i j h
      have hij : i ≠ j := by
        rintro rfl
        exact adjZ_irrefl i h
      have h2 := hx _ _ (fun h' => hij (σ.symm.injective h'))
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) hε0) 2
    have h2 := edgeSum_le _ _ h1
    have h3 : edgeSum (fun _ _ => ε ^ 2) = 192 * ε ^ 2 := by
      have h := edgeSum_fst (fun _ => ε ^ 2)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
      rw [h]
      push_cast
      ring
    rw [h3] at h2
    linarith
  have hB : 45 / 7 * dsq w ^ 2 ≤ (2.536 * dsq w) ^ 2 := by
    nlinarith [sq_nonneg (dsq w)]
  have key := lem_contact_sq w hw σ hσ (24 * ε) (2.536 * dsq w) (by positivity)
    (mul_nonneg (by norm_num) (dsq_nonneg w)) hedge hB
  apply near24_step ε (labDist w) hε0 hε (Real.sqrt_nonneg _) (by rw [hds]; exact ht)
  rw [hds]
  exact key

/-- Theorem 5.1, first statement: let `0 ≤ ε ≤ 3/2000`, and let `w_1, …, w_24` be unit vectors of
`ℝ⁴` with `⟨w_i, w_j⟩ ≤ 1/2 + ε` for `i ≠ j`; then there are a rotation `Q` and a bijection `σ`
with `Σ_i |w_i − Q u_{σ(i)}|² ≤ (27ε)²`. (Here from `ThmNear24`, with an orthogonal matrix `Q` in
place of a rotation; the sum is `labErr w σ Q`.) -/
theorem thm_near24_matrix (h51 : ThmNear24) (ε : ℝ) (w : Fin 24 → Fin 4 → ℝ) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 3 / 2000) (hw : ∀ i, w i ⬝ᵥ w i = 1) (hx : ∀ i j, i ≠ j → w i ⬝ᵥ w j ≤ 1 / 2 + ε) :
    ∃ σ : Equiv.Perm (Fin 24), ∃ Q ∈ orthogonalGroup (Fin 4) ℝ, labErr w σ Q ≤ (27 * ε) ^ 2 := by
  have h := pow_le_pow_left₀ (show 0 ≤ labDist w from Real.sqrt_nonneg _) (h51 ε w hε0 hε hw hx) 2
  rw [labDist, Real.sq_sqrt (dsq_nonneg w)] at h
  exact (dsq_le_iff w _).mp h

end D4Packing.Rigidity
