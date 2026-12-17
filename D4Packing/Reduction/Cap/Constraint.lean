/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Reduction.Cap.Deficit
import D4Packing.Reduction.Cap.Sound

/-!
# The linear constraints of the proof of Lemma 3.2

For unit vectors `z_i` of `ℝ⁴` with pairwise inner products at most `1/2` and a vector `v` of
nonnegative integers, `|Σ_i v_iz_i|² ≤ Γ(v)/20` (`norm_sq_le_gram`), which gives (B.1). With
`ϖ_i = E⟨e, z_i⟩` it gives the two integer forms `v · ϖ < U(v)` and `40 v · ϖ − Γ(v) ≤ 20E²` for
every `v` of length at most the number of vectors (`feas_of_vectors`). Here the notation `E` in
types denotes `ℝ⁴`, and the scale `E = 2^20` of the grid is `Bg`.
-/

namespace D4Packing.CapLemma

open Finset

local notation "E" => EuclideanSpace ℝ (Fin 4)

theorem lmin_le : ∀ (v : List ℕ) (i : ℕ), i < v.length → lmin v ≤ vget v i
  | [], i, h => by simp at h
  | [a], i, h => by
    have : i = 0 := by simp at h; omega
    subst this; simp [lmin, vget]
  | a :: b :: l, i, h => by
    rcases i with _ | i
    · simp [lmin, vget]
    · have h' : i < (b :: l).length := by simp at h ⊢; omega
      have := lmin_le (b :: l) i h'
      simp only [lmin, vget, List.getD_cons_succ] at this ⊢
      exact le_trans (min_le_right _ _) this

theorem half_cast (n : ℕ) (hn : 1 ≤ n) :
    ((3 * n * (n - 1) / 2 : ℕ) : ℝ) = 3 * (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hev : 2 ∣ 3 * n * (n - 1) := by
    have := Nat.even_mul_pred_self n
    rw [mul_assoc]; exact Dvd.dvd.mul_left (even_iff_two_dvd.mp this) 3
  rw [Nat.cast_div hev (by norm_num)]
  push_cast [Nat.cast_sub hn]
  ring

/-- The bound `|Σ_i v_iz_i|² ≤ Γ(v)/20` of the step "Linear constraints", from `d_ij ≥ 0`,
`v_iv_j ≥ v_min²` and the deficit bound. -/
theorem norm_sq_le_gram (z : ℕ → E) (w : List ℕ) (hu : ∀ i < w.length, ‖z i‖ = 1)
    (hp : ∀ i < w.length, ∀ j < w.length, i ≠ j → inner ℝ (z i) (z j) ≤ 1 / 2) :
    ‖∑ i ∈ range w.length, (vget w i : ℝ) • z i‖ ^ 2 ≤ (gram w : ℝ) / 20 := by
  set n := w.length with hn
  have hu' : ∀ i ∈ range n, ‖z i‖ = 1 := fun i hi => hu i (Finset.mem_range.mp hi)
  rw [gram_expand z (range n) hu' (fun i => (vget w i : ℝ))]
  set mn := (lmin w : ℝ) with hmn
  have hdd0 : ∀ i ∈ range n, ∀ j ∈ range n, 0 ≤ dd z i j := by
    intro i hi j hj
    by_cases hij : i = j
    · simp [dd, hij]
    · simp only [dd, hij, ite_false]
      linarith [hp i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hij]
  have hcm : ∀ i ∈ range n, mn ≤ (vget w i : ℝ) := by
    intro i hi; simp only [hmn]; exact_mod_cast lmin_le w i (Finset.mem_range.mp hi)
  have hm0 : 0 ≤ mn := by simp only [hmn]; positivity
  have hlow : mn ^ 2 * defi z (range n) ≤ ∑ i ∈ range n, ∑ j ∈ range n, (vget w i
      : ℝ) * vget w j * dd z i j := by
    unfold defi
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro j hj
    have h1 := hcm i hi; have h2 := hcm j hj; have h3 := hdd0 i hi j hj
    have : mn ^ 2 ≤ (vget w i : ℝ) * vget w j := by nlinarith
    exact mul_le_mul_of_nonneg_right this h3
  have hdefi0 : 0 ≤ defi z (range n) := by
    unfold defi
    exact Finset.sum_nonneg (fun i hi => Finset.sum_nonneg (fun j hj => hdd0 i hi j hj))
  have hgram : (gram w : ℝ) = 10 * ((∑ i ∈ range n, (vget w i : ℝ)) ^ 2
      + ∑ i ∈ range n, (vget w i : ℝ) ^ 2) -
      (if 5 ≤ n then ((3 * n * (n - 1) / 2 : ℕ) : ℝ) * mn ^ 2 else 0) := by
    simp only [gram, hmn, ← hn]
    generalize 3 * n * (n - 1) / 2 = K
    split_ifs <;> push_cast <;> ring
  rw [hgram]
  split_ifs with h5
  · rw [half_cast n (by omega)]
    have havg := avg_deficit z n h5 (fun i hi => hu i hi) (fun i hi j hj hij => hp i hi j hj hij)
    have : mn ^ 2 * (3 * (n : ℝ) * (n - 1) / 40) ≤ mn ^ 2 * defi z (range n) :=
      mul_le_mul_of_nonneg_left havg (by positivity)
    nlinarith
  · have : 0 ≤ mn ^ 2 * defi z (range n) := by positivity
    nlinarith

/-- The two integer forms of (B.1) hold for `ϖ_i = E⟨e, z_i⟩`: `v · ϖ < U(v)` and
`40 v · ϖ − Γ(v) ≤ 20E²` for every `v` of length at most `M`. -/
theorem feas_of_vectors (M : ℕ) (z : ℕ → E) (hu : ∀ i < M, ‖z i‖ = 1)
    (hp : ∀ i < M, ∀ j < M, i ≠ j → inner ℝ (z i) (z j) ≤ 1 / 2) (e : E) (he : ‖e‖ = 1) :
    Feas M (fun i => (Bg : ℝ) * inner ℝ e (z i)) := by
  intro w hw
  set n := w.length with hn
  set X := ∑ i ∈ range n, (vget w i : ℝ) • z i with hX
  have hX2 := norm_sq_le_gram z w (fun i hi => hu i (by omega)) (fun i hi j hj hij =>
      hp i (by omega) j (by omega) hij)
  rw [← hn, ← hX] at hX2
  have hB : (0 : ℝ) < Bg := by rw [Bg_real]; positivity
  have hdot : dotR w (fun i => (Bg : ℝ) * inner ℝ e (z i)) = Bg * inner ℝ e X := by
    simp only [dotR, ← hn, hX, inner_sum, real_inner_smul_right, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hex : inner ℝ e X ≤ ‖X‖ := by
    have := real_inner_le_norm e X; rw [he, one_mul] at this; exact this
  set q := (Bg : ℝ) * ‖X‖ with hq
  have hq0 : 0 ≤ q := by positivity
  have hdq : dotR w (fun i => (Bg : ℝ) * inner ℝ e (z i)) ≤ q := by
    rw [hdot, hq]; exact mul_le_mul_of_nonneg_left hex hB.le
  have hGr : 0 ≤ (gram w : ℝ) := by nlinarith [sq_nonneg ‖X‖]
  have hG : 0 ≤ gram w := by exact_mod_cast hGr
  have hq2 : 20 * q ^ 2 ≤ (gram w : ℝ) * (Bg : ℝ) ^ 2 := by
    rw [hq, mul_pow]; nlinarith [hX2, sq_nonneg (Bg : ℝ)]
  refine ⟨?_, ?_⟩
  · -- `v · ϖ < U(v)`
    set a := gram w * Bg ^ 2 with ha
    have ha0 : 0 ≤ a / 20 := Int.ediv_nonneg (by rw [ha]; positivity) (by norm_num)
    set N := (a / 20).toNat with hN
    have hNa : (N : ℤ) = a / 20 := Int.toNat_of_nonneg ha0
    have hlt : a < (a / 20 + 1) * 20 := Int.lt_ediv_add_one_mul_self a (by norm_num)
    have hlt' : (a : ℝ) < ((N : ℝ) + 1) * 20 := by
      have : (a : ℤ) < ((N : ℤ) + 1) * 20 := by rw [hNa]; exact hlt
      exact_mod_cast this
    have hsq : N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := Nat.lt_succ_sqrt N
    have hsq' : (N : ℝ) + 1 ≤ ((Nat.sqrt N : ℝ) + 1) ^ 2 := by
      have : N + 1 ≤ (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := hsq
      have : ((N + 1 : ℕ) : ℝ) ≤ ((Nat.sqrt N + 1) * (Nat.sqrt N + 1) : ℕ) := by exact_mod_cast this
      push_cast at this; nlinarith
    have haR : (a : ℝ) = (gram w : ℝ) * (Bg : ℝ) ^ 2 := by rw [ha]; push_cast; ring
    have hqlt : q ^ 2 < ((Nat.sqrt N : ℝ) + 1) ^ 2 := by nlinarith
    have hs0 : (0 : ℝ) ≤ (Nat.sqrt N : ℝ) + 1 := by positivity
    have hqs : q < (Nat.sqrt N : ℝ) + 1 := by nlinarith
    have hU : (Uv w : ℝ) = (Nat.sqrt N : ℝ) + 1 := by simp only [Uv, hN, ha]; push_cast; ring
    rw [hU]; linarith
  · -- `40 v · ϖ − Γ(v) ≤ 20E²`, as `40 v · ϖ ≤ 2√(20E²Γ(v)) ≤ 20E² + Γ(v)`
    have hB2 : (0 : ℝ) < (Bg : ℝ) ^ 2 := by positivity
    have key : 40 * q ≤ 20 * (Bg : ℝ) ^ 2 + gram w := by
      by_contra hcon
      push Not at hcon
      have h1 : (20 * (Bg : ℝ) ^ 2 + gram w) * (Bg : ℝ) ^ 2 < 40 * q * (Bg : ℝ) ^ 2 :=
        mul_lt_mul_of_pos_right hcon hB2
      nlinarith [sq_nonneg ((Bg : ℝ) ^ 2 - q)]
    linarith

end D4Packing.CapLemma
