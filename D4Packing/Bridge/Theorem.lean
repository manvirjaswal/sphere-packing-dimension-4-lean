/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Bridge.Param
import D4Packing.Bridge.RowM12Low
import D4Packing.Bridge.Cuts
import D4Packing.Bridge.GramFrame

/-!
# Proposition 5.5

Proposition 5.5, every `(4,24,318/625)` code with `𝓕 < 1` has labeling distance at most `3/5`,
assembled from the cases of its proof in Appendix D. For `m = 12` and `Σ ≤ 3/10` the boxes of
Section D.5 use the gaps at `R² = 3/4` listed in Section D.6, proved here from the line tables
(method (i) of Section D.4) and the gaps by exclusion (method (ii)). The inputs are Proposition 5.3,
Lemma D.6 and six finite checks of the certificates of Section D.6; Lemma D.4 is proved
(`lemGramframe`). Also Lemma D.5 with Lemma D.4 supplied.
-/

namespace D4Packing.Bridge
noncomputable section

/-- The gap `e`, in hundredths, that the boxes on `Σ ∈ [j/100, (j+1)/100]` use; `0` for `j ≥ 24`. -/
def bandE : ℕ → ℕ
  | 0 => 26 | 1 => 26 | 2 => 26 | 3 => 26 | 4 => 23 | 5 => 21 | 6 => 19 | 7 => 19 | 8 => 18
  | 9 => 17 | 10 => 16 | 11 => 15 | 12 => 14 | 13 => 13 | 14 => 13 | 15 => 12 | 16 => 12
  | 17 => 12 | 18 => 11 | 19 => 11 | 20 => 11 | 21 => 10 | 22 => 8 | 23 => 7 | _ => 0

/-- Every box on `Σ ∈ [j/100, (j+1)/100]` in `boxRaw` uses the gap `bandE j` hundredths. -/
theorem boxRaw_en : ∀ j < 30, ∀ k < 7, 4 * k ≤ j + 1 → (boxRaw j k).en = bandE j := by
  decide

theorem gap_cast {e s : ℚ} {e' s' : ℝ} (h : IsGap (e : ℝ) (s : ℝ) (3 / 4)) (he : (e : ℝ) = e')
    (hs : s' ≤ (s : ℝ)) : IsGap e' s' (3 / 4) := by
  subst he
  exact fun W hW hm hS => h W hW hm (hS.trans hs)

/-- A gap `n/100` at `(s, 3/4)` from the line table at `(c, b) = (3564/4096, n/100)` (method (i) of
Section D.4), for the patterns at `18/100`. -/
theorem line18_gap (hG : LemGramframe) (hC : LemC26) (hL : LineRowsCheck) (n : ℕ)
    (hn : n ∈ ({7, 10, 11, 12, 13, 14, 15, 16, 17} : Finset ℕ)) (s : ℚ) (hs0 : 0 ≤ s)
    (hs : s ≤ 3 / 8)
    (hr : 0 ≤ 3 * (3 / 8 : ℚ) - (3 / 8) ^ 2 / 2 - s * (3 / 4 - s) / 2 - (lineX n + 1 / 10 ^ 6))
    (hsq : (3 - 3 / 8 : ℚ) ^ 2 * (s * (3 / 4 - s))
      ≤ (3 * (3 / 8 : ℚ) - (3 / 8) ^ 2 / 2 - s * (3 / 4 - s) / 2 - (lineX n + 1 / 10 ^ 6)) ^ 2) :
    IsGap (((n : ℚ) / 100 : ℚ) : ℝ) (s : ℝ) (3 / 4) := by
  have hc : RoundCover (fun k => castM (classQ18 k)) (18 / 100) := by
    have e : (fun k => castM (classQ18 k)) = classM18 := funext castM_classQ18
    rw [e]
    exact hC.2
  have hb : (((n : ℚ) / 100 : ℚ) : ℝ) ≤ 18 / 100 := by
    have hn' : n ≤ 17 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      omega
    have : ((n : ℚ) / 100 : ℚ) ≤ 18 / 100 := by
      have : (n : ℚ) ≤ 17 := by exact_mod_cast hn'
      linarith
    have h2 := (Rat.cast_le (K := ℝ)).mpr this
    push_cast at h2 ⊢
    exact h2
  refine gap_of_lineRow hc (fun k i j => ?_) (fun k i => ?_) hG hb hs0 hs hr hsq (by norm_num)
    (Or.inl (by norm_num)) (hL.2 n hn)
  · simp only [classQ18, Matrix.of_apply]; rw [class18_symm k i j]
  · simp only [classQ18, Matrix.of_apply]; rw [class18_diag k i]; norm_num

/-- The gaps that the boxes of Section D.5 use, proved by (i) or (ii) of Section D.4: for `j < 24`,
`bandE j / 100` is a gap at `((j+1)/100, 3/4)`. The six gaps by exclusion of Section D.6 give the
bands `j = 1, …, 8` and `j = 22`, the line tables the others. -/
theorem band_gap (hG : LemGramframe) (hC : LemC26) (hL : LineRowsCheck) (hX : ExclChecks) :
    ∀ j : ℕ, j < 24 → IsGap ((bandE j : ℝ) / 100) (((j : ℝ) + 1) / 100) (3 / 4) := by
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := hX
  have g1 := excl_gap hG hC.1 (by norm_num) (by norm_num) (by norm_num) x1
  have g2 := excl_gap hG hC.1 (by norm_num) (by norm_num) (by norm_num) x2
  have g3 := excl_gap hG hC.1 (by norm_num) (by norm_num) (by norm_num) x3
  have g4 := excl_gap hG hC.1 (by norm_num) (by norm_num) (by norm_num) x4
  have g5 := excl_gap hG hC.1 (by norm_num) (by norm_num) (by norm_num) x5
  have g6 := excl_gap hG hC.1 (by norm_num) (by norm_num) (by norm_num) x6
  have hc26 : RoundCover (fun k => castM (classQ k)) (13 / 50) := by
    have e : (fun k => castM (classQ k)) = classM := funext castM_classQ
    rw [e]
    exact hC.1
  have g0 : IsGap (((26 / 100 : ℚ) : ℚ) : ℝ) ((1 / 100 : ℚ) : ℝ) (3 / 4) := by
    refine gap_of_lineRow (X := 573281 / 10 ^ 6) hc26 (fun k i j => ?_) (fun k i => ?_) hG
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inr ⟨by norm_num, ?_⟩) hL.1
    · simp only [classQ, Matrix.of_apply]; rw [class2_symm k i j]
    · simp only [classQ, Matrix.of_apply]; rw [class2_diag k i]; norm_num
    · apply kappaA_le_of_sq <;> norm_num
  have l := fun (n : ℕ) (hn : n ∈ ({7, 10, 11, 12, 13, 14, 15, 16, 17} : Finset ℕ)) (s : ℚ) =>
    line18_gap hG hC hL n hn s
  intro j hj
  interval_cases j
  · exact gap_cast g0 (by norm_num [bandE]) (by norm_num)
  · exact gap_cast g1 (by norm_num [bandE]) (by norm_num)
  · exact gap_cast g1 (by norm_num [bandE]) (by norm_num)
  · exact gap_cast g1 (by norm_num [bandE]) (by norm_num)
  · exact gap_cast g2 (by norm_num [bandE]) (by norm_num)
  · exact gap_cast g3 (by norm_num [bandE]) (by norm_num)
  · exact gap_cast g4 (by norm_num [bandE]) (by norm_num)
  · exact gap_cast g4 (by norm_num [bandE]) (by norm_num)
  · exact gap_cast g5 (by norm_num [bandE]) (by norm_num)
  · exact gap_cast (l 17 (by decide) (10 / 100) (by norm_num) (by norm_num) (by norm_num [lineX])
      (by norm_num [lineX])) (by norm_num [bandE]) (by norm_num)
  · exact gap_cast (l 16 (by decide) (11 / 100) (by norm_num) (by norm_num) (by norm_num [lineX])
      (by norm_num [lineX])) (by norm_num [bandE]) (by norm_num)
  · exact gap_cast (l 15 (by decide) (12 / 100) (by norm_num) (by norm_num) (by norm_num [lineX])
      (by norm_num [lineX])) (by norm_num [bandE]) (by norm_num)
  · exact gap_cast (l 14 (by decide) (13 / 100) (by norm_num) (by norm_num) (by norm_num [lineX])
      (by norm_num [lineX])) (by norm_num [bandE]) (by norm_num)
  · exact gap_cast (l 13 (by decide) (14 / 100) (by norm_num) (by norm_num) (by norm_num [lineX])
      (by norm_num [lineX])) (by norm_num [bandE]) (by norm_num)
  · exact gap_cast (l 13 (by decide) (15 / 100) (by norm_num) (by norm_num) (by norm_num [lineX])
      (by norm_num [lineX])) (by norm_num [bandE]) (by norm_num)
  · exact gap_cast (l 12 (by decide) (16 / 100) (by norm_num) (by norm_num) (by norm_num [lineX])
      (by norm_num [lineX])) (by norm_num [bandE]) (by norm_num)
  · exact gap_cast (l 12 (by decide) (17 / 100) (by norm_num) (by norm_num) (by norm_num [lineX])
      (by norm_num [lineX])) (by norm_num [bandE]) (by norm_num)
  · exact gap_cast (l 12 (by decide) (18 / 100) (by norm_num) (by norm_num) (by norm_num [lineX])
      (by norm_num [lineX])) (by norm_num [bandE]) (by norm_num)
  · exact gap_cast (l 11 (by decide) (19 / 100) (by norm_num) (by norm_num) (by norm_num [lineX])
      (by norm_num [lineX])) (by norm_num [bandE]) (by norm_num)
  · exact gap_cast (l 11 (by decide) (20 / 100) (by norm_num) (by norm_num) (by norm_num [lineX])
      (by norm_num [lineX])) (by norm_num [bandE]) (by norm_num)
  · exact gap_cast (l 11 (by decide) (21 / 100) (by norm_num) (by norm_num) (by norm_num [lineX])
      (by norm_num [lineX])) (by norm_num [bandE]) (by norm_num)
  · exact gap_cast (l 10 (by decide) (22 / 100) (by norm_num) (by norm_num) (by norm_num [lineX])
      (by norm_num [lineX])) (by norm_num [bandE]) (by norm_num)
  · exact gap_cast g6 (by norm_num [bandE]) (by norm_num)
  · exact gap_cast (l 7 (by decide) (24 / 100) (by norm_num) (by norm_num) (by norm_num [lineX])
      (by norm_num [lineX])) (by norm_num [bandE]) (by norm_num)

/-- **Proposition 5.5.** Every `(4,24,318/625)` code with `𝓕 < 1` has labeling distance at most
`3/5`. (With Proposition 5.3 (`PropCapture`), Lemma D.6 (`LemC26`) and six finite checks of the
certificates of Section D.6 as hypotheses: `TriM9Check`, `TriM10Check`, `TriM11Check` for (D.3) at
`m = 9, 10, 11`, `BoxesCheck` for the boxes of item (c) of Section D.5, `LineRowsCheck` for the ten
line tables and `ExclChecks` for the six gaps by exclusion.) -/
theorem thm_bridge_of_lemC26 (hcap : PropCapture) (hC : LemC26)
    (h9 : TriM9Check) (h10 : TriM10Check) (h11 : TriM11Check) (hB : BoxesCheck) (hL : LineRowsCheck)
    (hX : ExclChecks) (W : Fin 24 → E4) (hW : IsCode (318 / 625) W) (hF : Fen W < 1) :
    labDist W ≤ 3 / 5 := by
  refine thm_bridge_param 1 (by norm_num) hcap h9 h10 h11 (fun W hW hm hfar hS => ?_) W hW hF
  have hgap : ∀ j k : ℕ, j < 30 → k < 7 → 4 * k ≤ j + 1 → (boxRaw j k).en ≠ 0 →
      IsGap (((boxRaw j k).e : ℚ) : ℝ) (((j : ℝ) + 1) / 100) (3 / 4) := by
    intro j k hj hk h4 hen
    have he := boxRaw_en j hj k hk h4
    have hj24 : j < 24 := by
      by_contra hcon
      rw [he] at hen
      interval_cases j <;> simp [bandE] at hen hcon
    have := band_gap lemGramframe hC hL hX j hj24
    have e : (((boxRaw j k).e : ℚ) : ℝ) = (bandE j : ℝ) / 100 := by
      unfold BoxRaw.e
      rw [he]
      push_cast
      rfl
    rw [e]
    exact this
  have := caseBox hB hgap W hW hm hfar hS
  norm_num at this ⊢
  linarith

/-- **Lemma D.5.** Let the rows of `Ṽ` be unit vectors and `U` a half-frame, and put
`E_all = Σ_{i<j} (⟨v_i, v_j⟩ − ⟨u_i, u_j⟩)²`. If `E_all ≤ 9/2`, then
`min_O ‖Ṽ − UO‖_F² ≤ 3 − √(9 − 2E_all)`. (The first statement, with an `O ∈ O(4)` attaining the
bound in place of the minimum; `lem_halfframe` with Lemma D.4 supplied.) -/
theorem lem_halfframe_proved (V : Fin 12 → E4) (hV : ∀ k, ‖V k‖ = 1) (ρ : Fin 12 → Fin 24)
    (hρ : IsHalfFrame ρ) (hE : Eall V ρ ≤ 9 / 2) :
    ∃ O : O4, fitErr V ρ O ≤ 3 - Real.sqrt (9 - 2 * Eall V ρ) :=
  lem_halfframe lemGramframe V hV ρ hρ hE

/-- **Lemma D.5.** Let the rows of `Ṽ` be unit vectors and `U` a half-frame. Then `E_all ≤ L_lim`
implies `min_O ‖Ṽ − UO‖_F² ≤ t_0²`. (The second statement, for any `t_0` with `t_0² ≤ 3`, with
`L_lim = 3t_0² − t_0⁴/2` written out and an `O ∈ O(4)` attaining the bound; `lem_halfframe_lim` with
Lemma D.4 supplied.) -/
theorem lem_halfframe_lim_proved (V : Fin 12 → E4) (hV : ∀ k, ‖V k‖ = 1) (ρ : Fin 12 → Fin 24)
    (hρ : IsHalfFrame ρ) (t0 : ℝ) (ht : t0 ^ 2 ≤ 3) (hE : Eall V ρ ≤ 3 * t0 ^ 2 - t0 ^ 4 / 2) :
    ∃ O : O4, fitErr V ρ O ≤ t0 ^ 2 :=
  lem_halfframe_lim lemGramframe V hV ρ hρ t0 ht hE

end

end D4Packing.Bridge
