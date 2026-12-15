/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.Bridge

/-!
# Lemma E.1 (a) and (b): the ladders of 21 and 22 inner points

The closing through Lemma 4.2 with shortened windows (`close_short`) and for one rung of a ladder
(`rung_std`); Lemma E.1 (a) (`lemma_ladders_a`), through Lemma 6.11, and Lemma E.1 (b)
(`lemma_ladders_b`).
-/

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

/-- The closing through Lemma 4.2 with shortened windows, as after Lemma 4.2: if the points lie in
windows `[a_r, V_r]` and at `v_r ≤ V_r` the loss `K₁(a_r) − K₁(v_r)` exceeds `T`, then
`Σ K₁ ≥ 24 − σ` puts every point in `[a_r, v_r]`, and the certificate of the shortened system
closes. -/
theorem close_short (H : LemChord) {n : ℕ} (y : Fin n → E4) {κ : Type} (cls : Fin n → κ)
    (a V v : κ → ℝ)
    (σ : ℝ) (hnorm : ∀ i, 2 ≤ ‖y i‖) (hsep : Sep 2 y)
    (hwinV : ∀ i, a (cls i) ≤ ‖y i‖ ∧ ‖y i‖ ≤ V (cls i))
    (hav : ∀ i, a (cls i) ≤ v (cls i))
    (hshort : ∀ i, chordT cls a σ < K1 (a (cls i)) - K1 (v (cls i)))
    (hwin2 : ∀ i, 2 ≤ a (cls i) ∧ v (cls i) ≤ 2.64)
    (hK : ∀ i, K1 (v (cls i)) < K1 (a (cls i)))
    (hσ : 0 ≤ σ) (hT : 0 < chordT cls a σ) (k : ℕ) (hk0 : 0 < k) (hkn : k ≤ n)
    (hlow : ∀ i : Fin n, i.val < k → chordT cls a σ ≤ k * (K1 (a (cls i)) - K1 (v (cls i))))
    (C : ChordCheck cls a v σ) : ∑ i, K1 ‖y i‖ < 24 - σ := by
  by_contra hc
  push Not at hc
  have hloss : ∀ i, 0 ≤ K1 (a (cls i)) - K1 ‖y i‖ := fun i =>
    sub_nonneg.2 (K1_antitoneOn (Set.mem_Ici.2 (hwin2 i).1) (Set.mem_Ici.2 (hnorm i)) (hwinV i).1)
  have htot : ∑ i, (K1 (a (cls i)) - K1 ‖y i‖) ≤ chordT cls a σ := by
    rw [sum_sub_distrib]; unfold chordT; linarith
  have hwin : ∀ i, a (cls i) ≤ ‖y i‖ ∧ ‖y i‖ ≤ v (cls i) := by
    intro i
    refine ⟨(hwinV i).1, ?_⟩
    by_contra hgt
    push Not at hgt
    have h1 : K1 (a (cls i)) - K1 ‖y i‖ ≤ chordT cls a σ :=
      (single_le_sum (f := fun j => K1 (a (cls j)) - K1 ‖y j‖) (fun j _ => hloss j)
          (mem_univ i)).trans htot
    have h2 : K1 ‖y i‖ ≤ K1 (v (cls i)) :=
      K1_antitoneOn (Set.mem_Ici.2 (by linarith [(hwin2 i).1, hav i]))
          (Set.mem_Ici.2 (hnorm i)) hgt.le
    linarith [hshort i]
  exact absurd hc (not_le.2 (close_gen H y cls a v σ hnorm hsep hwin hwin2 hK hσ hT k hk0 hkn
      hlow C))

/-- A rung through Lemma 4.2: for `N` inner points (window `[2, 2.11525]`) and `m` outer points of
norm at most `R` (window `[2.115246, R]`), `σ = η` and `ū_r = min{1, A_r}`, if
`0 < T ≤ N(1 − K₁(2.11525))`, the certificate gives `Σ K₁ < 24 − η`. -/
theorem rung_std (H : LemChord) (N m : ℕ) (hN : 1 ≤ N) (η R : ℝ) (hη : 0 ≤ η)
    (hR1 : 2.115246 < R) (hR2 : R ≤ 2.572729)
    (hT : 0 < Tstd N m η) (hT2 : Tstd N m η ≤ N * (1 - K1 2.11525))
    (C : ChordCheck (cls2 (n := N + m) N) aStd (f2 2.11525 R) η) : RungBound N m η R := by
  intro Y hY hR
  obtain ⟨y, hsep, hin, hout, hmem, hsum⟩ := family_of_inout Y hY
  rw [hsum]
  have hρ1 := ρ_gt
  have hρ2 := ρ_lt
  have hTe : chordT (cls2 (n := N + m) N) aStd η = Tstd N m η := by
    rw [chordT_std (by omega) η, Nat.add_sub_cancel_left]
  refine close_gen H y (cls2 N) aStd (f2 2.11525 R) η (fun i => ?_) hsep (fun i => ?_) (fun i => ?_)
    (fun i => ?_) hη (by rw [hTe]; exact hT) N (by omega) (by omega) (fun i hi => ?_) C
  · by_cases h : i.val < N
    · exact (hin i h).1
    · linarith [(hout i (by omega)).1]
  · by_cases h : i.val < N
    · have hc : cls2 (n := N + m) N i = 0 := by unfold cls2; rw [if_pos h]
      rw [hc]; simp only [aStd, f2, ↓reduceIte]; exact ⟨(hin i h).1, by linarith [(hin i h).2]⟩
    · have hc : cls2 (n := N + m) N i = 1 := by unfold cls2; rw [if_neg h]
      rw [hc]; simp only [aStd, f2, Fin.isValue, one_ne_zero, ↓reduceIte]
      exact ⟨by linarith [(hout i (by omega)).1], hR _ (hmem i) (hout i (by omega)).1⟩
  · rcases cls2_cases N i with hc | hc <;> rw [hc] <;>
      simp only [aStd, f2, Fin.isValue, one_ne_zero, ↓reduceIte] <;> constructor <;> linarith
  · rcases cls2_cases N i with hc | hc <;> rw [hc] <;>
      simp only [aStd, f2, Fin.isValue, one_ne_zero, ↓reduceIte]
    · exact K1_lt_of_lt le_rfl (by norm_num) (by norm_num)
    · exact K1_lt_of_lt (by norm_num) hR1 hR2
  · have hc : cls2 (n := N + m) N i = 0 := by unfold cls2; rw [if_pos hi]
    rw [hc, hTe]; simp only [aStd, f2, ↓reduceIte]; rw [K1_two]; exact hT2

/-! ### Part (a): the ladder of `N = 21` -/

/-- The rows `(m, R_m, η_m)` of Table 3 for 21 inner points and `m = 6, …, 9`. -/
noncomputable def rungs21 : List (ℕ × ℝ × ℝ) :=
  [(6, 2.425, 0.1416), (7, 2.45, 0.08042), (8, 2.470, 0.03345), (9, 2.492, 0.00008)]

/-- The certificates of the ladder of 21 inner points exclude the systems of Lemma 4.2 with
`ū_r = min{1, A_r}`: for `m = 5`, with the shortened windows `[2, 2.112042]`, `[2.115246, 2.279325]`
and `σ = η₅ = 0.22314`; for each row of `rungs21`, with the windows `[2, 2.11525]`,
`[2.115246, R_m]` and `σ = η_m`. -/
def CheckLadder21 : Prop :=
  ChordCheck (cls2 (n := 21 + 5) 21) aStd (f2 2.112042 2.279325) 0.22314 ∧
  ∀ r ∈ rungs21, ChordCheck (cls2 (n := 21 + r.1) 21) aStd (f2 2.11525 r.2.1) r.2.2

theorem T5_eq : Tstd 21 5 0.22314 = 21 + 5 * P 0.115246 - 24 + 0.22314 := by
  unfold Tstd; rw [K1_a1]; push_cast; ring

/-- The start of the ladder of 21 inner points: 21 inner and five outer points have
`Σ K₁ < 24 − 0.22314`. -/
theorem ladder21_start (H : LemChord)
    (C : ChordCheck (cls2 (n := 21 + 5) 21) aStd (f2 2.112042 2.279325) 0.22314) :
    ∀ Y, InOut 21 5 Y → ∑ y ∈ Y, K1 ‖y‖ < 24 - 0.22314 := by
  intro Y hY
  obtain ⟨y, hsep, hin, hout, hmem, hsum⟩ := family_of_inout Y hY
  rw [hsum]
  have hρ1 := ρ_gt
  have hρ2 := ρ_lt
  have hζ := ζ_bounds
  have hTe : chordT (cls2 (n := 21 + 5) 21) aStd 0.22314 = Tstd 21 5 0.22314 := by
    rw [chordT_std (by omega) 0.22314]
  have hv0 : K1 2.112042 = P 0.112042 := by rw [K1_P (by norm_num) (by norm_num)]; norm_num
  have hv1 : K1 2.279325 = P 0.279325 := by rw [K1_P (by norm_num) (by norm_num)]; norm_num
  have hs0 : Tstd 21 5 0.22314 < 1 - K1 2.112042 := by rw [T5_eq, hv0]; unfold P; norm_num
  have hs1 : Tstd 21 5 0.22314 < K1 2.115246 - K1 2.279325 := by
      rw [T5_eq, hv1, K1_a1]; unfold P; norm_num
  have hT : 0 < Tstd 21 5 0.22314 := by rw [T5_eq]; unfold P; norm_num
  refine close_short H y (cls2 21) aStd (f2 2.11525 2.64) (f2 2.112042 2.279325) 0.22314
      (fun i => ?_) hsep
    (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) (by norm_num)
        (by rw [hTe]; exact hT)
    21 (by norm_num) (by norm_num) (fun i hi => ?_) C
  · by_cases h : i.val < 21
    · exact (hin i h).1
    · linarith [(hout i (by omega)).1]
  · by_cases h : i.val < 21
    · have hc : cls2 (n := 21 + 5) 21 i = 0 := by unfold cls2; rw [if_pos h]
      rw [hc]; simp only [aStd, f2, ↓reduceIte]; exact ⟨(hin i h).1, by linarith [(hin i h).2]⟩
    · have hc : cls2 (n := 21 + 5) 21 i = 1 := by unfold cls2; rw [if_neg h]
      rw [hc]; simp only [aStd, f2, Fin.isValue, one_ne_zero, ↓reduceIte]
      exact ⟨by linarith [(hout i (by omega)).1], by linarith [(hout i (by omega)).2]⟩
  · rcases cls2_cases 21 i with hc | hc <;> rw [hc] <;>
      simp only [aStd, f2, Fin.isValue, one_ne_zero, ↓reduceIte] <;> norm_num
  · rcases cls2_cases 21 i with hc | hc <;> rw [hc] <;>
      simp only [aStd, f2, Fin.isValue, one_ne_zero, ↓reduceIte] <;> rw [hTe]
    · rw [K1_two]; exact hs0
    · exact hs1
  · rcases cls2_cases 21 i with hc | hc <;> rw [hc] <;>
      simp only [aStd, f2, Fin.isValue, one_ne_zero, ↓reduceIte] <;> norm_num
  · rcases cls2_cases 21 i with hc | hc <;> rw [hc] <;>
      simp only [aStd, f2, Fin.isValue, one_ne_zero, ↓reduceIte]
    · exact K1_lt_of_lt le_rfl (by norm_num) (by norm_num)
    · exact K1_lt_of_lt (by norm_num) (by norm_num) (by norm_num)
  · have hc : cls2 (n := 21 + 5) 21 i = 0 := by unfold cls2; rw [if_pos hi]
    rw [hc, hTe]; simp only [aStd, f2, ↓reduceIte]; rw [K1_two]
    have : 0 ≤ 1 - K1 2.112042 := by linarith
    push_cast; nlinarith

theorem Tstd_bounds (N m : ℕ) (η : ℝ) :
    (N : ℝ) + m * 0.62798 - 24 + η ≤ Tstd N m η ∧ Tstd N m η <
        (N : ℝ) + m * 0.62799 - 24 + η + 1e-9 := by
  have h := K1_a1_bounds
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  unfold Tstd
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0; norm_num
  · have : (1 : ℝ) ≤ m := by exact_mod_cast h0
    constructor <;> nlinarith

/-- **Lemma E.1 (a).** Let `Y` have `N` inner and `m` outer points, and let `R_m` and `η_m` be as in
Table 3. If `N = 21` and `5 ≤ m ≤ 9`, that is, in the pairs `(26,21)` to `(30,21)`, then
`Σ K₁ < 24 − η_m`. (From Lemma 4.2 and `CheckLadder21`.) -/
theorem lemma_ladders_a (H : LemChord) (C : CheckLadder21) :
    ∀ p ∈ ([(5, 0.22314), (6, 0.1416), (7, 0.08042), (8, 0.03345), (9, 0.00008)] : List (ℕ × ℝ)),
      ∀ Y, InOut 21 p.1 Y → ∑ y ∈ Y, K1 ‖y‖ < 24 - p.2 := by
  have hv0 := K1_v0_bounds
  have rung : ∀ r ∈ rungs21, RungBound 21 r.1 r.2.2 r.2.1 := by
    intro r hr
    have hC := C.2 r hr
    simp only [rungs21, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> dsimp only at hC ⊢ <;>
      refine rung_std H 21 _ (by norm_num) _ _ (by norm_num) (by norm_num)
          (by norm_num) ?_ ?_ hC <;>
      · have := K1_a1_bounds; unfold Tstd; push_cast; linarith [this.1, this.2]
  have b5 := ladder21_start H C.1
  have r6 := rung (6, 2.425, 0.1416) (by simp [rungs21])
  have r7 := rung (7, 2.45, 0.08042) (by simp [rungs21])
  have r8 := rung (8, 2.470, 0.03345) (by simp [rungs21])
  have r9 := rung (9, 2.492, 0.00008) (by simp [rungs21])
  have b6 := lem_removal 21 6 0.22314 0.1416 2.425 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) b5 r6
    (by rw [K1_P (by norm_num) (by norm_num)]; unfold P; norm_num)
  have b7 := lem_removal 21 7 0.1416 0.08042 2.45 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) b6 r7
    (by rw [K1_P (by norm_num) (by norm_num)]; unfold P; norm_num)
  have b8 := lem_removal 21 8 0.08042 0.03345 2.470 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) b7 r8
    (by rw [K1_P (by norm_num) (by norm_num)]; unfold P; norm_num)
  have b9 := lem_removal 21 9 0.03345 0.00008 2.492 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) b8 r9
    (by rw [K1_P (by norm_num) (by norm_num)]; unfold P; norm_num)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  exacts [b5, b6, b7, b8, b9]

/-! ### Part (b): the rungs of `N = 22` -/

/-- The rows `(m, R_m, η_m)` of Table 3 for 22 inner points and `m = 6, …, 9`. -/
noncomputable def rungs22 : List (ℕ × ℝ × ℝ) :=
  [(6, 2.485, 0.0622), (7, 2.500, 0.0332), (8, 2.517, 0.01265), (9, 2.535, 0.00008)]

/-- The four certificates of Lemma E.1 (b) exclude, for each row of `rungs22`, the system of Lemma
4.2 with the windows `[2, 2.11525]`, `[2.115246, R_m]`, `σ = η_m` and `ū_r = min{1, A_r}`. -/
def CheckLadder22 : Prop :=
  ∀ r ∈ rungs22, ChordCheck (cls2 (n := 22 + r.1) 22) aStd (f2 2.11525 r.2.1) r.2.2

/-- **Lemma E.1 (b).** Let `Y` have `N` inner and `m` outer points, and let `R_m` and `η_m` be as in
Table 3. If `N = 22` and `6 ≤ m ≤ 9`, that is, in the pairs `(28,22)` to `(31,22)`, and all outer
norms are at most `R_m`, then `Σ K₁ < 24 − η_m`. (From Lemma 4.2 and `CheckLadder22`.) -/
theorem lemma_ladders_b (H : LemChord) (C : CheckLadder22) :
    ∀ r ∈ rungs22, RungBound 22 r.1 r.2.2 r.2.1 := by
  have hv0 := K1_v0_bounds
  intro r hr
  have hC := C r hr
  simp only [rungs22, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> dsimp only at hC ⊢ <;>
    refine rung_std H 22 _ (by norm_num) _ _ (by norm_num) (by norm_num) (by norm_num) ?_ ?_ hC <;>
    · have := K1_a1_bounds; unfold Tstd; push_cast; linarith [this.1, this.2]

end D4Packing.CasePairs
