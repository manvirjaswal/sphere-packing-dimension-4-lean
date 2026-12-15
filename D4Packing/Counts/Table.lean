/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Counts.Defs

/-!
# Lemmas for the proof of Theorem 3.1

Monotonicity of `G` and `g`, the bounds `1.057623 < r_w < 1.057624`, counting lemmas for families
listed by nondecreasing norm, and the steps that apply Proposition 3.7 to such a family. The points
are a family `z : Fin n → ℝ⁴` with nondecreasing half-norms, so that `z ⟨k - 1, _⟩` has the
half-norm `h_k` of the paper.
-/

namespace D4Packing.PackingBounds

open Real Finset

theorem G_antitone : Antitone G := by
  intro a b hab
  unfold G
  have h1 : max (2.64 - b) 0 ≤ max (2.64 - a) 0 := max_le_max (by linarith) le_rfl
  have h0 : 0 ≤ max (2.64 - b) 0 := le_max_right _ _
  gcongr

theorem r_w_gt : (1.057623 : ℝ) < r_w := by
  unfold r_w; rw [Real.lt_sqrt (by norm_num)]; norm_num

theorem r_w_lt : r_w < 1.057624 := by
  unfold r_w; rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem ρ_eq : ρ = 2 * r_w := by
  unfold ρ r_w
  rw [show (2000 / 447 : ℝ) = 2 ^ 2 * (500 / 447) by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

section Helpers

variable {n : ℕ}

theorem card_filter_val_lt {k : ℕ} (hk : k ≤ n) :
    (univ.filter (fun i : Fin n => i.val < k)).card = k := by
  have : (univ.filter (fun i : Fin n => i.val < k)).map Fin.valEmbedding = range k := by
    ext j; simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hj; exact ⟨⟨j, by omega⟩, hj, rfl⟩
  rw [← card_map, this, card_range]

theorem sum_tail_le (f : Fin n → ℝ) (u : ℕ → ℝ) (k : ℕ)
    (hf : ∀ i : Fin n, k ≤ i.val → f i ≤ u (i.val + 1)) :
    ∑ i ∈ univ.filter (fun i : Fin n => ¬ i.val < k), f i ≤ ∑ j ∈ Ico k n, u (j + 1) := by
  have hmap : (univ.filter (fun i : Fin n => ¬ i.val < k)).map Fin.valEmbedding = Ico k n := by
    ext j
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico, not_lt]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨hi, i.isLt⟩
    · intro hj; exact ⟨⟨j, hj.2⟩, hj.1, rfl⟩
  calc ∑ i ∈ univ.filter (fun i : Fin n => ¬ i.val < k), f i
      ≤ ∑ i ∈ univ.filter (fun i : Fin n => ¬ i.val < k), u (i.val + 1) :=
        sum_le_sum fun i hi => hf i (by simpa using hi)
    _ = ∑ j ∈ Ico k n, u (j + 1) := by
        rw [← hmap, sum_map]; rfl
theorem injective_of_sep {c : ℝ} (hc : 0 < c) {z : Fin n → E4} (hs : Sep c z) :
    Function.Injective z := by
  intro i j h
  by_contra hij
  have := hs i j hij
  rw [h, dist_self] at this
  linarith

/-- The image of the first `k` points as a finite set. -/
noncomputable def head (z : Fin n → E4) (k : ℕ) : Finset E4 :=
  (univ.filter (fun i : Fin n => i.val < k)).image z

theorem head_card {z : Fin n → E4} (hz : Function.Injective z) {k : ℕ} (hk : k ≤ n) :
    (head z k).card = k := by
  unfold head; rw [card_image_of_injective _ hz, card_filter_val_lt hk]

theorem head_sum {z : Fin n → E4} (hz : Function.Injective z) (k : ℕ) (f : E4 → ℝ) :
    ∑ w ∈ head z k, f w = ∑ i ∈ univ.filter (fun i : Fin n => i.val < k), f (z i) := by
  unfold head; rw [sum_image (fun a _ b _ h => hz h)]

theorem head_sep {z : Fin n → E4} (hs : Sep 1 z) (k : ℕ) : SepSet 1 (head z k) := by
  intro a ha b hb hab
  simp only [head, mem_image, mem_filter, mem_univ, true_and] at ha hb
  obtain ⟨i, -, rfl⟩ := ha; obtain ⟨j, -, rfl⟩ := hb
  exact hs i j (fun h => hab (h ▸ rfl))

theorem sepset_univ {z : Fin n → E4} (hs : Sep 1 z) : SepSet 1 (univ.image z) := by
  intro a ha b hb hab
  simp only [mem_image, mem_univ, true_and] at ha hb
  obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
  exact hs i j (fun h => hab (h ▸ rfl))

/-- In a nondecreasing family, the indices with value `≤ r` are the first `N` ones. -/
theorem lt_count_iff (h : Fin n → ℝ) (hm : Monotone h) (r : ℝ) (i : Fin n) :
    h i ≤ r ↔ i.val < (univ.filter (fun j => h j ≤ r)).card := by
  constructor
  · intro hi
    have hsub : Iic i ⊆ univ.filter (fun j => h j ≤ r) := by
      intro j hj; simp only [mem_Iic] at hj
      simp only [mem_filter, mem_univ, true_and]; exact (hm hj).trans hi
    have := card_le_card hsub
    rw [Fin.card_Iic] at this; omega
  · intro hi
    by_contra hc; push_neg at hc
    have hsub : univ.filter (fun j => h j ≤ r) ⊆ Iio i := by
      intro j hj; simp only [mem_filter, mem_univ, true_and] at hj
      simp only [mem_Iio]
      by_contra hji; push_neg at hji
      have := hm hji; linarith
    have := card_le_card hsub
    rw [Fin.card_Iio] at this; omega

end Helpers

section Steps

variable {n : ℕ} (z : Fin n → E4)

/-- Proposition 3.7 (a) at the last index: for `n = 25, 26, 27` points with half-norms at least `1`,
listed by nondecreasing half-norm, with mutual distances at least `1` and `Σ g ≥ 24`, the largest
half-norm exceeds the row's `R`. -/
theorem last_step_a (H : PropMixed) (hm : Monotone (fun i => ‖z i‖)) (hr : ∀ i, 1 ≤ ‖z i‖)
    (hs : Sep 1 z) (hsum : 24 ≤ ∑ i, g ‖z i‖) (R : ℝ) (hrow : (n, R) ∈
      ([(25, 1.021), (26, 1.070), (27, 1.100)] : List (ℕ × ℝ))) (hn : 0 < n) :
    R < ‖z ⟨n - 1, by omega⟩‖ := by
  by_contra hle; push_neg at hle
  have hz := injective_of_sep one_pos hs
  have h1 := H.1 n R hrow (univ.image z) (by rw [card_image_of_injective _ hz]; simp)
    (by
      intro w hw; simp only [mem_image, mem_univ, true_and] at hw
      obtain ⟨i, rfl⟩ := hw
      exact ⟨hr i, le_trans (hm (show i ≤ ⟨n - 1, by omega⟩ from by
        rw [Fin.le_def]; simp; omega)) hle⟩)
    (sepset_univ hs)
  rw [sum_image (fun a _ b _ h => hz h)] at h1
  linarith

/-- Proposition 3.7 (b) for a whole family: for a row `(n, n₀, 1.32)`, points with half-norms in
`[1, 1.32]`, mutual distances at least `1`, at most `n₀` of them inner, cannot have `Σ g ≥ 24`. -/
theorem mixed_b (H : PropMixed) (hr : ∀ i, 1 ≤ ‖z i‖) (hs : Sep 1 z) (hsum : 24 ≤ ∑ i, g ‖z i‖)
    (a : ℕ) (R : ℝ) (hrow : (n, a, R) ∈ ([(28, 19, 1.32), (29, 19, 1.32), (30, 20, 1.32),
      (31, 20, 1.32), (32, 21, 1.32)] : List (ℕ × ℕ × ℝ)))
    (hR : ∀ i, ‖z i‖ ≤ R) (hN : (univ.filter (fun i => ‖z i‖ ≤ r_w)).card ≤ a) : False := by
  have hz := injective_of_sep one_pos hs
  have h1 := H.2 n a R hrow (univ.image z) (by rw [card_image_of_injective _ hz]; simp)
    (by
      intro w hw; simp only [mem_image, mem_univ, true_and] at hw
      obtain ⟨i, rfl⟩ := hw; exact ⟨hr i, hR i⟩)
    (sepset_univ hs)
    (by rw [filter_image, card_image_of_injective _ hz]; exact hN)
  rw [sum_image (fun a _ b _ h => hz h)] at h1
  linarith

end Steps

end D4Packing.PackingBounds
