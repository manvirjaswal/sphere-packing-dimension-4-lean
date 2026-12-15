/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.Pair2624Caps

/-!
# Lemma 6.4 for rows 1–10 of Table 4

Lemma 6.4 for the first ten slices of `(26,24)` (`vertex_bound`): 24 inner entries in `[0, c₀]` with
weight `Γ(2 + d₀t)`, the entry of the smaller outer point in `[l_o, c₁]` with weight
`Γ(2.115 + d₁t)`, and the entry of the point `k` of norm `q` in `[l_k, c₁]` with weight
`Γ(2.115 + d₁t)` for `t > l_k` and `W_k` at `l_k`; the check `VB` lists the vertices of the box with
entry sum `1`.
-/

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases Filter Topology

/-! ### Counting entries in a block -/

theorem block_all : ∀ {n : ℕ} (t : Fin n → ℝ) (c : ℝ) (W : ℝ → ℝ), (∀ i, t i = 0 ∨ t i = c) →
    ∃ K : ℕ, K ≤ n ∧ ∑ i, t i = K * c ∧ ∑ i, W (t i) = K * W c + ((n : ℝ) - K) * W 0
  | 0, t, c, W, _ => ⟨0, le_rfl, by simp, by simp⟩
  | n + 1, t, c, W, h => by
    obtain ⟨K, hK, h1, h2⟩ := block_all (fun i => t i.succ) c W (fun i => h i.succ)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, h1, h2]
    rcases h 0 with h0 | h0
    · exact ⟨K, by omega, by rw [h0]; ring, by rw [h0]; push_cast; ring⟩
    · exact ⟨K + 1, by omega, by rw [h0]; push_cast; ring, by rw [h0]; push_cast; ring⟩

theorem block_j {n : ℕ} (t : Fin n → ℝ) (c : ℝ) (W : ℝ → ℝ) (j : Fin n)
    (h : ∀ i, i ≠ j → t i = 0 ∨ t i = c) :
    ∃ K : ℕ, K ≤ n ∧ ∑ i, t i = K * c + t j ∧
      ∑ i, W (t i) = K * W c + ((n : ℝ) - 1 - K) * W 0 + W (t j) := by
  obtain ⟨K, hK, h1, h2⟩ := block_all (Function.update t j 0) c W (fun i => by
    by_cases hi : i = j
    · subst hi; simp
    · rw [Function.update_of_ne hi]; exact h i hi)
  have key : ∀ g : ℝ → ℝ, ∑ i, g (Function.update t j 0 i) = ∑ i, g (t i) - g (t j) + g 0 := by
    intro g
    rw [← add_sum_erase univ _ (mem_univ j), ← add_sum_erase univ (fun i => g (t i)) (mem_univ j)]
    simp only [Function.update_self]
    rw [sum_congr rfl (fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)])]
    ring
  have k1 := key (fun x => x)
  have k2 := key W
  refine ⟨K, hK, by linarith, by linarith⟩

/-! ### The box of the first ten slices -/

theorem sum26 (f : Fin 26 → ℝ) :
    ∑ i, f i = ∑ j : Fin 24, f (j.castSucc.castSucc) + f i24 + f i25 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; rfl

/-- The lower ends of the entries: `0` for the inner points, `l_o` and `l_k` for the two outer
points. -/
noncomputable def lo26 (lo lk : ℝ) (i : Fin 26) : ℝ :=
    if i.val < 24 then 0 else if i.val = 24 then lo else lk
/-- The upper ends of the entries: `c₀` for the inner points, `c₁` for the outer ones. -/
noncomputable def hi26 (c0 c1 : ℝ) (i : Fin 26) : ℝ := if i.val < 24 then c0 else c1
/-- The weight of the entry of `k`: `W_k` up to `l_k`, and `Γ(2.115 + d₁t)` above. -/
noncomputable def omk (Γ : ℝ → ℝ) (d1 lk Wk : ℝ) (t : ℝ) : ℝ :=
    if t ≤ lk then Wk else Γ (2.115 + d1 * t)
/-- The weights `ω_i` of the 26 entries. -/
noncomputable def om26 (Γ : ℝ → ℝ) (d0 d1 lk Wk : ℝ) (i : Fin 26) (t : ℝ) : ℝ :=
  if i.val < 24 then Γ (2 + d0 * t) else if i.val = 24 then Γ (2.115 + d1 * t) else omk Γ d1 lk Wk t
/-- The entries `t_i = (s_i − a_{r_i})/d_{r_i}` of a configuration, the entry of `k` raised to at
least `l_k`. -/
noncomputable def tt26 (d0 d1 lk : ℝ) (s : Fin 26 → ℝ) (i : Fin 26) : ℝ :=
  if i.val < 24 then (s i - 2) / d0 else if i.val = 24 then (s i - 2.115) / d1
    else max lk ((s i - 2.115) / d1)

/-- The vertex bound of the first ten slices: at every point of the box with entry sum `1` and at
most one entry inside its interval, the sum of the weights is less than `24 − η`, listed by the free
entry (an inner one, that of the smaller outer point, or that of `k`) and the number `K` of the
other inner entries at `c₀`. -/
def VB (Γ : ℝ → ℝ) (d0 d1 c0 c1 lo lk Wk η : ℝ) : Prop :=
  (∀ K : ℕ, K ≤ 24 → ∀ e e' tf : ℝ, (e = lo ∨ e = c1) → (e' = lk ∨ e' = c1) → 0 ≤ tf → tf ≤ c0 →
      K * c0 + tf + e + e' = 1 →
      K * Γ (2 + d0 * c0) + (23 - K) * Γ (2 + d0 * 0) + Γ (2 + d0 * tf) + Γ (2.115 + d1 * e) +
        omk Γ d1 lk Wk e' < 24 - η) ∧
  (∀ K : ℕ, K ≤ 24 → ∀ e' tf : ℝ, (e' = lk ∨ e' = c1) → lo ≤ tf → tf ≤ c1 → K * c0 + tf + e' = 1 →
      K * Γ (2 + d0 * c0) + (24 - K) * Γ (2 + d0 * 0) + Γ (2.115 + d1 * tf) + omk Γ d1 lk Wk e' <
          24 - η) ∧
  (∀ K : ℕ, K ≤ 24 → ∀ e tf : ℝ, (e = lo ∨ e = c1) → lk ≤ tf → tf ≤ c1 → K * c0 + e + tf = 1 →
      K * Γ (2 + d0 * c0) + (24 - K) * Γ (2 + d0 * 0) + Γ (2.115 + d1 * e) + omk Γ d1 lk Wk tf <
          24 - η)

theorem cc_lt (j : Fin 24) : ((j.castSucc.castSucc : Fin 26)).val < 24 := by simp
theorem i24_val : (i24 : Fin 26).val = 24 := rfl
theorem i25_val : (i25 : Fin 26).val = 25 := rfl

/-- Lemma 6.4 for the first ten slices of `(26,24)`, with the check `VB`. -/
theorem vertex_bound (Γ : ℝ → ℝ) (hc : ConvexOn ℝ (Set.Icc 2 2.64) Γ)
    (ha : AntitoneOn Γ (Set.Icc 2 2.64))
    (hcont : Continuous Γ) (d0 d1 lo lk Wk q1 η : ℝ) (hd0 : 0 < d0) (hd1 : 0 < d1) (hq1 : q1 ≤ 2.64)
    (hlo : 0 ≤ lo) (hlo1 : lo < (q1 - 2.115) / d1) (hlk : 0 ≤ lk) (hlk1 : lk < (q1 - 2.115) / d1)
    (hll : lo + lk ≤ 1) (hW : Γ (2.115 + d1 * lk) ≤ Wk)
    (V : VB Γ d0 d1 (0.11525 / d0) ((q1 - 2.115) / d1) lo lk Wk η)
    (s : Fin 26 → ℝ) (hin : ∀ j : Fin 24,
        2 ≤ s j.castSucc.castSucc ∧ s j.castSucc.castSucc ≤ 2.11525)
    (h24 : 2.115 + d1 * lo ≤ s i24 ∧ s i24 ≤ q1) (h25 : 2.115 ≤ s i25 ∧ s i25 ≤ q1)
    (hW25 : s i25 ≤ 2.115 + d1 * lk → Γ (s i25) ≤ Wk)
    (hL : 1 ≤ ∑ j : Fin 24, (s j.castSucc.castSucc - 2) / d0 + (s i24 - 2.115) / d1 +
      max lk ((s i25 - 2.115) / d1)) :
    ∑ i, Γ (s i) < 24 - η := by
  set c0 := 0.11525 / d0 with hc0
  set c1 := (q1 - 2.115) / d1 with hc1
  have hc0p : 0 < c0 := div_pos (by norm_num) hd0
  have hd0c0 : d0 * c0 = 0.11525 := by rw [hc0]; field_simp
  have hd1c1 : d1 * c1 = q1 - 2.115 := by rw [hc1]; field_simp
  have hq1' : 2.115 < q1 := by
    have : 0 < c1 := lt_of_le_of_lt hlo hlo1
    have := mul_pos hd1 this; linarith
  have mem0 : ∀ t, 0 ≤ t → t ≤ c0 → 2 + d0 * t ∈ Set.Icc (2:ℝ) 2.64 := fun t h0 h1 =>
    ⟨by nlinarith, by nlinarith⟩
  have mem1 : ∀ t, 0 ≤ t → t ≤ c1 → 2.115 + d1 * t ∈ Set.Icc (2:ℝ) 2.64 := fun t h0 h1 =>
    ⟨by nlinarith, by nlinarith⟩
  have n24 : ¬ (24:ℕ) < 24 := by norm_num
  have n25a : ¬ (25:ℕ) < 24 := by norm_num
  have n25b : ¬ (25:ℕ) = 24 := by norm_num
  -- the pulled-back weights
  have P0 := affine_pull (a := 2) (v := 2.11525) hd0
      (hc.subset (Set.Icc_subset_Icc le_rfl (by norm_num))
    (convex_Icc _ _)) (ha.mono (Set.Icc_subset_Icc le_rfl (by norm_num))) hcont.continuousOn
  have P1 := affine_pull (a := 2.115) (v := q1) hd1
      (hc.subset (Set.Icc_subset_Icc (by norm_num) hq1)
    (convex_Icc _ _)) (ha.mono (Set.Icc_subset_Icc (by norm_num) hq1)) hcont.continuousOn
  have e0 : (2.11525 - 2) / d0 = c0 := by rw [hc0]; norm_num
  rw [e0] at P0
  -- Lemma 6.4
  have hlc : ∀ i, lo26 lo lk i < hi26 c0 c1 i := fun i => by
    unfold lo26 hi26; split_ifs <;> linarith
  have hlsum : ∑ i, lo26 lo lk i ≤ 1 := by
    rw [sum26]; simp only [lo26, cc_lt, ↓reduceIte, sum_const_zero, i24_val, i25_val, n24, n25a,
        n25b]; linarith
  have hanti : ∀ i, AntitoneOn (om26 Γ d0 d1 lk Wk i) (Set.Icc (lo26 lo lk i) (hi26 c0 c1 i)) := by
    intro i
    unfold om26 lo26 hi26
    by_cases h1 : i.val < 24
    · simp only [h1, ↓reduceIte]; exact P0.2.1
    · by_cases h2 : i.val = 24
      · simp only [h1, h2, ↓reduceIte, lt_self_iff_false]
        exact P1.2.1.mono (Set.Icc_subset_Icc hlo le_rfl)
      · simp only [h1, h2, ↓reduceIte, lt_self_iff_false]
        intro x hx y hy hxy
        simp only [omk]
        by_cases hy' : y ≤ lk
        · rw [if_pos hy', if_pos (le_trans hxy hy')]
        · rw [if_neg hy']
          by_cases hx' : x ≤ lk
          · rw [if_pos hx']
            exact le_trans (ha (mem1 _ hlk hlk1.le) (mem1 _ (by linarith [hy.1]) hy.2)
              (by nlinarith)) hW
          · rw [if_neg hx']
            exact P1.2.1 ⟨by linarith [hx.1], hx.2⟩ ⟨by linarith [hy.1], hy.2⟩ hxy
  have hconv : ∀ i, ConvexOn ℝ (Set.Ioo (lo26 lo lk i) (hi26 c0 c1 i)) (om26 Γ d0 d1 lk Wk i) := by
    intro i
    unfold om26 lo26 hi26
    by_cases h1 : i.val < 24
    · simp only [h1, ↓reduceIte]; exact P0.1.subset Set.Ioo_subset_Icc_self (convex_Ioo _ _)
    · by_cases h2 : i.val = 24
      · simp only [h1, h2, ↓reduceIte, lt_self_iff_false]
        exact P1.1.subset (fun t ht => ⟨by linarith [ht.1], ht.2.le⟩) (convex_Ioo _ _)
      · simp only [h1, h2, ↓reduceIte, lt_self_iff_false]
        refine (P1.1.subset (fun t ht => ⟨by linarith [ht.1], ht.2.le⟩) (convex_Ioo _ _)).congr ?_
        intro t ht; simp only [omk]; rw [if_neg (not_le.2 ht.1)]
  -- the weight of `k` near its ends
  have hg : Continuous (fun t => Γ (2.115 + d1 * t)) := by fun_prop
  have hk_right : ∀ L, Tendsto (omk Γ d1 lk Wk) (𝓝[>] lk) (𝓝 L) → L ≤ omk Γ d1 lk Wk lk := by
    intro L hL
    have heq : omk Γ d1 lk Wk =ᶠ[𝓝[>] lk] (fun t => Γ (2.115 + d1 * t)) :=
      eventually_nhdsWithin_of_forall fun t ht => by simp only [omk]; rw [if_neg (not_le.2 ht)]
    have h1 := (hg.tendsto lk).mono_left (nhdsWithin_le_nhds (s := Set.Ioi lk))
    have h2 := tendsto_nhds_unique (hL.congr' heq) h1
    simp only [omk]; rw [if_pos le_rfl, h2]; exact hW
  have hk_left : ∀ L, Tendsto (omk Γ d1 lk Wk) (𝓝[<] c1) (𝓝 L) → L ≤ omk Γ d1 lk Wk c1 := by
    intro L hL
    have heq : omk Γ d1 lk Wk =ᶠ[𝓝[<] c1] (fun t => Γ (2.115 + d1 * t)) := by
      filter_upwards [Ioo_mem_nhdsLT hlk1] with t ht
      simp only [omk]; rw [if_neg (not_le.2 ht.1)]
    have h1 := (hg.tendsto c1).mono_left (nhdsWithin_le_nhds (s := Set.Iio c1))
    have h2 := tendsto_nhds_unique (hL.congr' heq) h1
    simp only [omk]; rw [if_neg (not_le.2 hlk1), h2]
  have hlend : ∀ i L, Tendsto (om26 Γ d0 d1 lk Wk i) (𝓝[>] (lo26 lo lk i)) (𝓝 L) →
      L ≤ om26 Γ d0 d1 lk Wk i (lo26 lo lk i) := by
    intro i
    unfold om26 lo26
    by_cases h1 : i.val < 24
    · simp only [h1, ↓reduceIte]
      exact (ends_of_continuousOn hc0p (by fun_prop)).1
    · by_cases h2 : i.val = 24
      · simp only [h1, h2, ↓reduceIte, lt_self_iff_false];
          exact (ends_of_continuousOn hlo1 (by fun_prop)).1
      · simp only [h1, h2, ↓reduceIte, lt_self_iff_false]; exact hk_right
  have hcend : ∀ i L, Tendsto (om26 Γ d0 d1 lk Wk i) (𝓝[<] (hi26 c0 c1 i)) (𝓝 L) →
      L ≤ om26 Γ d0 d1 lk Wk i (hi26 c0 c1 i) := by
    intro i
    unfold om26 hi26
    by_cases h1 : i.val < 24
    · simp only [h1, ↓reduceIte]
      exact (ends_of_continuousOn hc0p (by fun_prop)).2
    · by_cases h2 : i.val = 24
      · simp only [h1, h2, ↓reduceIte, lt_self_iff_false];
          exact (ends_of_continuousOn hlo1 (by fun_prop)).2
      · simp only [h1, h2, ↓reduceIte, lt_self_iff_false]; exact hk_left
  obtain ⟨-, H⟩ := lem_finite (lo26 lo lk) (hi26 c0 c1)
      (fun i => by unfold lo26; split_ifs <;> linarith)
    hlc hlsum (om26 Γ d0 d1 lk Wk) hanti hconv hlend hcend
  -- the entries of the configuration
  have hbox : InBox (lo26 lo lk) (hi26 c0 c1) (tt26 d0 d1 lk s) := by
    intro i
    unfold lo26 hi26 tt26
    by_cases h1 : i.val < 24
    · simp only [h1, ↓reduceIte]
      obtain ⟨j, rfl⟩ : ∃ j : Fin 24, i = j.castSucc.castSucc := ⟨⟨i.val, h1⟩, Fin.ext (by simp)⟩
      have := hin j
      refine ⟨div_nonneg (by linarith) hd0.le, ?_⟩
      rw [hc0]; exact div_le_div_of_nonneg_right (by linarith) hd0.le
    · by_cases h2 : i.val = 24
      · simp only [h1, h2, ↓reduceIte, lt_self_iff_false]
        obtain rfl : i = i24 := Fin.ext h2
        refine ⟨?_, ?_⟩
        · rw [le_div_iff₀ hd1]; linarith [h24.1]
        · rw [hc1]; exact div_le_div_of_nonneg_right (by linarith [h24.2]) hd1.le
      · simp only [h1, h2, ↓reduceIte, lt_self_iff_false]
        obtain rfl : i = i25 := Fin.ext (by rw [i25_val]; omega)
        refine ⟨le_max_left _ _, max_le hlk1.le ?_⟩
        rw [hc1]; exact div_le_div_of_nonneg_right (by linarith [h25.2]) hd1.le
  have hL' : 1 ≤ ∑ i, tt26 d0 d1 lk s i := by
    rw [sum26]; simp only [tt26, cc_lt, ↓reduceIte, i24_val, i25_val, n24, n25a, n25b, if_true];
        linarith
  have hle : ∑ i, Γ (s i) ≤ ∑ i, om26 Γ d0 d1 lk Wk i (tt26 d0 d1 lk s i) := by
    refine sum_le_sum fun i _ => ?_
    unfold om26 tt26
    by_cases h1 : i.val < 24
    · simp only [h1, ↓reduceIte]; rw [mul_div_cancel₀ _ hd0.ne']; ring_nf; exact le_rfl
    · by_cases h2 : i.val = 24
      · simp only [h1, h2, ↓reduceIte, lt_self_iff_false]; rw [mul_div_cancel₀ _ hd1.ne']; ring_nf;
          exact le_rfl
      · simp only [h1, h2, ↓reduceIte, lt_self_iff_false]
        obtain rfl : i = i25 := Fin.ext (by rw [i25_val]; omega)
        unfold omk
        by_cases h3 : (s i25 - 2.115) / d1 ≤ lk
        · rw [max_eq_left h3, if_pos le_rfl]
          apply hW25
          rw [div_le_iff₀ hd1] at h3; linarith
        · push Not at h3
          rw [max_eq_right h3.le, if_neg (not_le.2 h3), mul_div_cancel₀ _ hd1.ne']; ring_nf;
              exact le_rfl
  obtain ⟨t', ht', hvle⟩ := H _ hbox hL'
  refine lt_of_le_of_lt (le_trans hle hvle) ?_
  -- evaluation at the vertex
  obtain ⟨htb, hts, hcd⟩ := ht'
  obtain ⟨i0, hi0⟩ := vert_split _ _ t' ⟨htb, hts, hcd⟩
  rw [sum26] at hts ⊢
  simp only [om26, cc_lt, ↓reduceIte, i24_val, i25_val, n24, n25a, n25b, if_true, if_false] at hts ⊢
  have hend : ∀ i, i ≠ i0 → (i.val < 24 → t' i = 0 ∨ t' i = c0) ∧
      (i.val = 24 → t' i = lo ∨ t' i = c1) ∧
      (i.val = 25 → t' i = lk ∨ t' i = c1) := by
    intro i hi
    have := hi0 i hi
    unfold lo26 hi26 at this
    refine ⟨fun h => by simpa [h] using this, fun h => by simpa [h] using this, fun h => ?_⟩
    have h' : ¬ i.val < 24 := by omega
    have h'' : ¬ i.val = 24 := by omega
    simpa [h', h''] using this
  have hb : ∀ i, lo26 lo lk i ≤ t' i ∧ t' i ≤ hi26 c0 c1 i := htb
  have b24 := hb i24; have b25 := hb i25
  simp only [lo26, hi26, i24_val, i25_val, n24, n25a, n25b, if_false] at b24 b25
  set tin : Fin 24 → ℝ := fun j => t' j.castSucc.castSucc with htin
  by_cases hA : i0.val < 24
  · -- an inner entry is free
    obtain ⟨j0, hj0⟩ : ∃ j : Fin 24, j.castSucc.castSucc = i0 := ⟨⟨i0.val, hA⟩, Fin.ext (by simp)⟩
    have hj : ∀ j, j ≠ j0 → tin j = 0 ∨ tin j = c0 := fun j hj =>
      ((hend _ (fun h => hj (by
          rw [← hj0] at h; exact Fin.castSucc_injective _ (Fin.castSucc_injective _ h)))).1
        (cc_lt j))
    obtain ⟨K, hK, hs1, hs2⟩ := block_j tin c0 (fun t => Γ (2 + d0 * t)) j0 hj
    have ne24 : i24 ≠ i0 := fun h => by rw [← h, i24_val] at hA; exact n24 hA
    have ne25 : i25 ≠ i0 := fun h => by rw [← h, i25_val] at hA; exact n25a hA
    have e24 := (hend i24 ne24).2.1 i24_val
    have e25 := (hend i25 ne25).2.2 i25_val
    have hbj := hb i0
    rw [← hj0] at hbj; simp only [lo26, hi26, cc_lt, ↓reduceIte] at hbj
    have := V.1 K hK (t' i24) (t' i25) (tin j0) e24 e25 hbj.1 hbj.2 (by
      simp only [htin] at hs1 ⊢; linarith)
    simp only [htin] at hs2
    rw [hs2]; push_cast at this ⊢; linarith
  · have hall : ∀ j : Fin 24, tin j = 0 ∨ tin j = c0 := fun j =>
      (hend _ (fun h => hA (by rw [← h]; exact cc_lt j))).1 (cc_lt j)
    obtain ⟨K, hK, hs1, hs2⟩ := block_all tin c0 (fun t => Γ (2 + d0 * t)) hall
    simp only [htin] at hs1 hs2
    by_cases hB : i0.val = 24
    · have ne25 : i25 ≠ i0 := fun h => by rw [← h, i25_val] at hB; exact n25b hB
      have e25 := (hend i25 ne25).2.2 i25_val
      have := V.2.1 K hK (t' i25) (t' i24) e25 b24.1 b24.2 (by linarith)
      rw [hs2]; push_cast at this ⊢; linarith
    · have ne24 : i24 ≠ i0 := fun h => by rw [← h, i24_val] at hB; exact hB rfl
      have e24 := (hend i24 ne24).2.1 i24_val
      have := V.2.2 K hK (t' i24) (t' i25) e24 b25.1 b25.2 (by linarith)
      rw [hs2]; push_cast at this ⊢; linarith

end D4Packing.CasePairs
