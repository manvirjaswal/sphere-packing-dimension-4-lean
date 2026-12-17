/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.Hyps

/-!
# Lemma 6.4 applied to a weight

Tools for the bound of Lemma 6.4 in the closings of Section 6: the shape of a point of `Vert` (all
entries but one at an end, `vert_split`), the class counts at such a point (`vertex_counts`), and
Lemma 6.4 for a weight `Σ w(s_i)` with `t_i = (s_i − a_{r_i})/d_{r_i}` and
`ω_i(t) = w(a_{r_i} + d_{r_i} t)` (`finite_apply`).
-/

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

/-- At a point of `Vert l c` all entries but (at most) one are at an end of their interval. -/
theorem vert_split {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (l c t : ι → ℝ)
    (ht : t ∈ Vert l c) :
    ∃ i0, ∀ i, i ≠ i0 → t i = l i ∨ t i = c i := by
  obtain ⟨hbox, -, hcard⟩ := ht
  by_cases hE : (innerIdx l c t).Nonempty
  · obtain ⟨i0, hi0⟩ := hE
    refine ⟨i0, fun i hi => ?_⟩
    have hin : i ∉ innerIdx l c t := fun h => hi (Finset.card_le_one.1 hcard i h i0 hi0)
    simp only [innerIdx, mem_filter, mem_univ, true_and, not_and_or, not_lt] at hin
    rcases hin with h | h
    · exact Or.inl (le_antisymm h (hbox i).1)
    · exact Or.inr (le_antisymm (hbox i).2 h)
  · obtain ⟨i0⟩ := ‹Nonempty ι›
    refine ⟨i0, fun i _ => ?_⟩
    have hin : i ∉ innerIdx l c t := fun h => hE ⟨i, h⟩
    simp only [innerIdx, mem_filter, mem_univ, true_and, not_and_or, not_lt] at hin
    rcases hin with h | h
    · exact Or.inl (le_antisymm h (hbox i).1)
    · exact Or.inr (le_antisymm (hbox i).2 h)

/-- The class counts at a point of `Vert`: if every entry `i ≠ i₀` is `0` or `c_{r_i}`, with `K_r`
the number of such entries of class `r` equal to `c_r` and `M_r` the number of the entries `i ≠ i₀`
of class `r`, `Σ_{i ≠ i₀} t_i = Σ_r K_r c_r` and
`Σ_{i ≠ i₀} W_{r_i}(t_i) = Σ_r (K_r W_r(c_r) + (M_r − K_r) W_r(0))`. -/
theorem vertex_counts {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (cl : ι → κ)
    (c : κ → ℝ) (_hc : ∀ r, c r ≠ 0) (W : κ → ℝ → ℝ) (t : ι → ℝ) (i0 : ι)
    (ht : ∀ i, i ≠ i0 → t i = 0 ∨ t i = c (cl i)) :
    ∑ i ∈ univ.erase i0, t i =
        ∑ r, ((((univ.erase i0).filter (fun i => cl i = r ∧ t i = c r)).card : ℝ) * c r) ∧
      ∑ i ∈ univ.erase i0, W (cl i) (t i) =
        ∑ r, ((((univ.erase i0).filter (fun i => cl i = r ∧ t i = c r)).card : ℝ) * W r (c r) +
          ((((univ.erase i0).filter (fun i => cl i = r)).card : ℝ) -
            (((univ.erase i0).filter (fun i => cl i = r ∧ t i = c r)).card : ℝ)) * W r 0) := by
  set S := univ.erase i0
  -- within a class, the entries are `c_r` (counted) or `0`
  have hsplit : ∀ (F : κ → ℝ → ℝ) (r : κ),
      ∑ i ∈ S.filter (fun i => cl i = r), F r (t i) =
        ((S.filter (fun i => cl i = r ∧ t i = c r)).card : ℝ) * F r (c r) +
        (((S.filter (fun i => cl i = r)).card : ℝ) - ((S.filter
            (fun i => cl i = r ∧ t i = c r)).card : ℝ)) *
          F r 0 := by
    intro F r
    rw [← sum_filter_add_sum_filter_not (S.filter (fun i => cl i = r)) (fun i => t i = c r)]
    have e1 : (S.filter (fun i => cl i = r)).filter (fun i => t i = c r) =
        S.filter (fun i => cl i = r ∧ t i = c r) := by rw [filter_filter]
    have h1 : ∑ i ∈ (S.filter (fun i => cl i = r)).filter (fun i => t i = c r), F r (t i) =
        ∑ i ∈ (S.filter (fun i => cl i = r)).filter (fun i => t i = c r), F r (c r) :=
      sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]
    have h2 : ∑ i ∈ (S.filter (fun i => cl i = r)).filter (fun i => ¬ t i = c r), F r (t i) =
        ∑ i ∈ (S.filter (fun i => cl i = r)).filter (fun i => ¬ t i = c r), F r 0 := by
      refine sum_congr rfl fun i hi => ?_
      simp only [mem_filter, S, mem_erase, mem_univ, and_true] at hi
      rcases ht i hi.1.1 with h | h
      · rw [h]
      · exact absurd (hi.1.2 ▸ h) hi.2
    have hc2 : ((S.filter (fun i => cl i = r)).filter (fun i => ¬ t i = c r)).card =
        (S.filter (fun i => cl i = r)).card - (S.filter (fun i => cl i = r ∧ t i = c r)).card := by
      have := card_filter_add_card_filter_not (s := S.filter (fun i => cl i = r))
          (fun i => t i = c r)
      rw [e1] at this; omega
    rw [h1, h2, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, e1]
    have hle : (S.filter (fun i => cl i = r ∧ t i = c r)).card ≤
        (S.filter (fun i => cl i = r)).card :=
      card_le_card (fun i hi => by simp only [mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.1⟩)
    rw [hc2, Nat.cast_sub hle]
  constructor
  · rw [← sum_fiberwise S cl t]
    refine sum_congr rfl fun r _ => ?_
    have := hsplit (fun _ x => x) r
    rw [this]; ring
  · rw [← sum_fiberwise S cl (fun i => W (cl i) (t i))]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_congr rfl (fun i hi => by rw [(mem_filter.1 hi).2])]
    exact hsplit W r

/-- Convexity, monotonicity and continuity pass from `w` on `[a, v]` to `t ↦ w(a + d t)` on
`[0, (v - a)/d]`. -/
theorem affine_pull {w : ℝ → ℝ} {a v d : ℝ} (hd : 0 < d)
    (hconv : ConvexOn ℝ (Set.Icc a v) w) (hanti : AntitoneOn w (Set.Icc a v))
    (hcont : ContinuousOn w (Set.Icc a v)) :
    ConvexOn ℝ (Set.Icc 0 ((v - a) / d)) (fun t => w (a + d * t)) ∧
      AntitoneOn (fun t => w (a + d * t)) (Set.Icc 0 ((v - a) / d)) ∧
      ContinuousOn (fun t => w (a + d * t)) (Set.Icc 0 ((v - a) / d)) := by
  have hmem : ∀ t ∈ Set.Icc 0 ((v - a) / d), a + d * t ∈ Set.Icc a v := by
    intro t ht
    have h2 : d * t ≤ v - a := by
      have := ht.2; rw [le_div_iff₀ hd] at this; linarith
    exact ⟨by nlinarith [ht.1], by linarith⟩
  refine ⟨⟨convex_Icc _ _, fun x hx y hy α β hα hβ hαβ => ?_⟩, fun x hx y hy hxy => ?_, ?_⟩
  · have e : a + d * (α • x + β • y) = α • (a + d * x) + β • (a + d * y) := by
      simp only [smul_eq_mul]; linear_combination (-a) * hαβ
    simp only [smul_eq_mul] at e ⊢
    rw [e]
    exact hconv.2 (hmem x hx) (hmem y hy) hα hβ hαβ
  · exact hanti (hmem x hx) (hmem y hy) (by nlinarith)
  · exact hcont.comp (by fun_prop) (fun t ht => hmem t ht)

/-- Lemma 6.4 for a weight: for points with `s_i ∈ [a_{r_i}, v_{r_i}]`, steps `d_r > 0`,
`L = Σ (s_i − a_{r_i})/d_{r_i} ≥ 1` and `w` convex, nonincreasing and continuous on each window,
there is a point `t'` of `Vert 0 c`, `c_r = (v_r − a_r)/d_r`, with
`Σ w(s_i) ≤ Σ w(a_{r_i} + d_{r_i} t'_i)`. -/
theorem finite_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℝ) (cl : ι → κ)
    (a v d : κ → ℝ)
    (w : ℝ → ℝ) (hd : ∀ i, 0 < d (cl i)) (hav : ∀ i, a (cl i) < v (cl i))
    (hs : ∀ i, a (cl i) ≤ s i ∧ s i ≤ v (cl i))
    (hconv : ∀ i, ConvexOn ℝ (Set.Icc (a (cl i)) (v (cl i))) w)
    (hanti : ∀ i, AntitoneOn w (Set.Icc (a (cl i)) (v (cl i))))
    (hcont : ∀ i, ContinuousOn w (Set.Icc (a (cl i)) (v (cl i))))
    (hL : 1 ≤ ∑ i, (s i - a (cl i)) / d (cl i)) :
    ∃ t' ∈ Vert (fun _ => (0 : ℝ)) (fun i => (v (cl i) - a (cl i)) / d (cl i)),
      ∑ i, w (s i) ≤ ∑ i, w (a (cl i) + d (cl i) * t' i) := by
  have P := fun i => affine_pull (hd i) (hconv i) (hanti i) (hcont i)
  have hc0 : ∀ i, (0 : ℝ) < (v (cl i) - a (cl i)) / d (cl i) := fun i =>
      div_pos (by linarith [hav i]) (hd i)
  obtain ⟨-, H⟩ := lem_finite (fun _ => (0 : ℝ)) (fun i => (v (cl i) - a (cl i)) / d (cl i))
      (fun _ => le_rfl)
    hc0 (by simp) (fun i t => w (a (cl i) + d (cl i) * t)) (fun i => (P i).2.1)
    (fun i => (P i).1.subset Set.Ioo_subset_Icc_self (convex_Ioo _ _))
    (fun i => (ends_of_continuousOn (hc0 i) (P i).2.2).1)
        (fun i => (ends_of_continuousOn (hc0 i) (P i).2.2).2)
  have hbox : InBox (fun _ => (0 : ℝ)) (fun i => (v (cl i) - a (cl i)) / d (cl i))
      (fun i => (s i - a (cl i)) / d (cl i)) := fun i =>
    ⟨div_nonneg (by linarith [(hs i).1]) (hd i).le,
        div_le_div_of_nonneg_right (by linarith [(hs i).2]) (hd i).le⟩
  obtain ⟨t', ht', hle⟩ := H _ hbox hL
  refine ⟨t', ht', le_trans (le_of_eq ?_) hle⟩
  refine sum_congr rfl fun i _ => ?_
  congr 1; field_simp [(hd i).ne']; ring

/-! ### The weights -/

theorem G_convexOn : ConvexOn ℝ (Set.Icc 2 2.64) G := by
  have : Set.EqOn G (fun s => ((2.64 - s) / 0.64) ^ 2) (Set.Icc 2 2.64) := fun s hs => G_eq hs.2
  refine ConvexOn.congr ?_ this.symm
  have h : ConvexOn ℝ Set.univ (fun s : ℝ => ((2.64 - s) / 0.64) ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ => ?_⟩
    simp only [smul_eq_mul]
    obtain rfl : β = 1 - α := by linarith
    have key : α * ((2.64 - x) / 0.64) ^ 2 + (1 - α) * ((2.64 - y) / 0.64) ^ 2 -
        ((2.64 - (α * x + (1 - α) * y)) / 0.64) ^ 2 = α * (1 - α) * (x - y) ^ 2 / 0.4096 := by ring
    have : 0 ≤ α * (1 - α) * (x - y) ^ 2 / 0.4096 :=
      div_nonneg (mul_nonneg (mul_nonneg hα hβ) (sq_nonneg _)) (by norm_num)
    linarith
  exact h.subset (Set.subset_univ _) (convex_Icc _ _)

theorem G_continuous : Continuous G := by unfold G; fun_prop

theorem K1_continuous : Continuous K1 := by
  have hG := G_continuous
  unfold K1; fun_prop

end D4Packing.CasePairs
