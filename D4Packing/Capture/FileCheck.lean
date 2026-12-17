/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Capture.Weights

/-!
# Soundness of the coefficient check for a level-two certificate

The finite rational conditions in `SliceCoeffCheck` imply the real certificate check
`SliceFileCheck`. Both conditions are defined in `D4Packing.StatementDefs`.
-/

namespace D4Packing.Capture.Files

open MvPolynomial SA Matrix D4Packing.SlicePolynomials
open scoped RealInnerProductSpace

/-! ### Pieces -/

lemma l1_real {σ : Type} (P : MvPolynomial σ ℚ) :
    ((l1 P : ℚ) : ℝ) = ∑ d ∈ P.support, |(P.coeff d : ℝ)| := by
  unfold l1; push_cast; rfl

lemma abs_le_l1 {σ : Type} (P : MvPolynomial σ ℚ) (x : σ → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    |aeval x P| ≤ ((l1 P : ℚ) : ℝ) := by
  rw [l1_real]; exact abs_aeval_le P x hx

lemma r1P_eval (p : Prog) (c : Cert) :
    aeval (fun _ : Fin 1 => (0 : ℝ)) (r1P p c) = ((r1Q p c : ℚ) : ℝ) := by
  have h := (saHom_aeval (fun _ : Fin 1 => (0 : ℝ))).map_sosFam p c 1 [X 0]
  have h2 := saHom_cast.map_sosFam p c 1 [(0 : ℚ)]
  simp only [List.map_cons, List.map_nil, aeval_X, Rat.cast_zero] at h h2
  unfold r1P r1Q
  rw [map_neg, map_add, aeval_C, algebraMap_real, h]
  push_cast
  rw [h2]

lemma eps2_ge (p : Prog) (c : Cert) (ci : Nat) (h1 : 1 ≤ ci) (h4 : ci ≤ 4) :
    l1 (r2Z p c ci) ≤ eps2 p c := by
  unfold eps2
  interval_cases ci <;> simp

lemma toBlocks_b (c : Cert) (t : Fin 11) : c.toBlocks.b t = ((c.toQ.b t : ℚ) : ℝ) := by
  rw [← toQ_toReal]; rfl

/-- The cell of `x` holds `x`, with `l < u`. -/
lemma cell_eq_true (c : Cert) (hc : c.cells = cellsStd) (x : ℝ) (h1 : -1 ≤ x) (h2 : x ≤ capA) :
    1 ≤ cellOfR x ∧ cellOfR x ≤ 4 ∧
    (((c.cells.getD (cellOfR x - 1) (0, 1)).1 : ℚ) : ℝ) ≤ x ∧
    x ≤ (((c.cells.getD (cellOfR x - 1) (0, 1)).2 : ℚ) : ℝ) ∧
    (c.cells.getD (cellOfR x - 1) (0, 1)).1 < (c.cells.getD (cellOfR x - 1) (0, 1)).2 := by
  rw [hc]
  unfold cellOfR capA at *
  split_ifs with ha hb hd <;> simp [cellsStd] <;> norm_num <;>
    constructor <;> linarith

lemma sosPair_nonneg (c : Cert) (ci : Nat)
    (h : BlockPD (c.block s!"pair {ci} 1") 9 ∧ BlockPD (c.block s!"pair {ci} 2") 8)
    (x : ℝ) (hl : (((c.cells.getD (ci - 1) (0, 1)).1 : ℚ) : ℝ) ≤ x)
    (hu : x ≤ (((c.cells.getD (ci - 1) (0, 1)).2 : ℚ) : ℝ)) : 0 ≤ sosPair c ci x := by
  unfold sosPair
  simp only
  refine add_nonneg (sosVal_nonneg _ (den_pos c).le _ _ fun wv hwv => ?_)
    (sosVal_nonneg _ (den_pos c).le _ _ fun wv hwv => ?_)
  · simp only [List.mem_singleton] at hwv
    subst hwv
    refine ⟨by rw [ofRat_real]; norm_num, ?_⟩
    simpa using h.1
  · simp only [List.mem_singleton] at hwv
    subst hwv
    refine ⟨?_, by simpa using h.2⟩
    simp only [ofRat_real]
    exact mul_nonneg (by linarith) (by linarith)

lemma pW_nonneg (t : ℝ) : 0 ≤ pW t := by unfold pW; exact mul_self_nonneg _

/-! ### The checks `SliceCheckSem` from the check on the files -/

theorem sem_of_coeff (p : Prog) (c : Cert) (h : SliceCoeffCheck p c) :
    SliceCheckSem (sliceSem p c (l1 (r1P p c)) (eps2 p c) (eps3 p c) (eps4 p c)) where
  r1_le := by
    show |SliceCertSem.r1 _| ≤ _
    rw [← eval_r1 p c, ← r1P_eval]
    exact abs_le_l1 _ _ (fun _ => by simp)
  r2_le := by
    intro x hx1 hx2
    obtain ⟨hc1, hc4, hl, hu, hlu⟩ := cell_eq_true c h.cells x hx1 hx2
    set ci := cellOfR x
    set l := (c.cells.getD (ci - 1) (0, 1)).1
    set u := (c.cells.getD (ci - 1) (0, 1)).2
    have hlu' : ((l : ℚ) : ℝ) < ((u : ℚ) : ℝ) := by exact_mod_cast hlu
    set z : ℝ := (2 * x - l - u) / (u - l) with hz
    have hzx : (((u - l : ℚ) : ℝ) * z + ((l + u : ℚ) : ℝ)) / 2 = x := by
      rw [hz]; push_cast; field_simp; ring
    have hz1 : |z| ≤ 1 := by
      rw [hz, abs_le]
      constructor
      · rw [le_div_iff₀ (by linarith)]; linarith
      · rw [div_le_iff₀ (by linarith)]; linarith
    have hev := eval_r2Z p c ci z
    rw [hzx, eval_r2P p c (l1 (r1P p c)) (eps2 p c) (eps3 p c) (eps4 p c) ci x] at hev
    have hb := abs_le_l1 (r2Z p c ci) (fun _ => z) (fun _ => hz1)
    rw [hev] at hb
    refine le_trans (le_of_eq ?_) (hb.trans (by
      show ((l1 (r2Z p c ci) : ℚ) : ℝ) ≤
          ((eps2 p c : ℚ) : ℝ); exact_mod_cast eps2_ge p c ci hc1 hc4))
    rfl
  r3_le := by
    intro x1 x2 x3 h1 h2 h3
    have := abs_le_l1 (r3P p c) ![x1, x2, x3] (fun i => by fin_cases i <;> simpa)
    rw [eval_r3P p c (l1 (r1P p c)) (eps2 p c) (eps3 p c) (eps4 p c)] at this
    exact this
  r4_le := by
    intro x1 x2 x3 x4 x5 x6 h1 h2 h3 h4 h5 h6
    have := abs_le_l1 (r4P p c) ![x1, x2, x3, x4, x5, x6] (fun i => by fin_cases i <;> simpa)
    rw [eval_r4P p c (l1 (r1P p c)) (eps2 p c) (eps3 p c) (eps4 p c)] at this
    exact this
  S1_nn := by
    show 0 ≤ sosFam p c 1 [(0 : ℝ)]
    refine sosFam_nonneg p c 1 [(0 : ℝ)] fun m hm hf wv hwv => ⟨?_, ?_⟩
    · rw [pev1_eq]
      refine weight_nonneg_of allowed1 _ (fun g hg => ?_) _ (h.w1 m hm hf wv hwv)
      simp [allowed1] at hg; subst hg; simp
    · obtain ⟨hlen, hpd⟩ := h.multPD m hm wv hwv
      rw [hlen]; exact hpd
  S2_nn := by
    intro x hx1 hx2
    obtain ⟨hc1, hc4, hl, hu, -⟩ := cell_eq_true c h.cells x hx1 hx2
    exact sosPair_nonneg c _ (h.pairPD _ hc1 hc4) x hl hu
  S3_nn := by
    intro w1 w2 w3 n1 n2 n3 c12 c13 c23
    show 0 ≤ sosFam p c 3 [⟪w1, w2⟫, ⟪w1, w3⟫, ⟪w2, w3⟫]
    refine sosFam_nonneg p c 3 [⟪w1, w2⟫, ⟪w1, w3⟫, ⟪w2, w3⟫] fun m hm hf wv hwv => ⟨?_, ?_⟩
    · rw [show [⟪w1, w2⟫, ⟪w1, w3⟫, ⟪w2, w3⟫] = [(![⟪w1, w2⟫, ⟪w1, w3⟫, ⟪w2, w3⟫] : Fin 3 → ℝ) 0,
          ![⟪w1, w2⟫, ⟪w1, w3⟫, ⟪w2, w3⟫] 1, ![⟪w1, w2⟫, ⟪w1, w3⟫, ⟪w2, w3⟫] 2] from rfl, pev3_eq]
      exact weight_nonneg_of allowed3 _ (allowed3_nonneg w1 w2 w3 n1 n2 n3 c12 c13
          c23) _ (h.w3 m hm hf wv hwv)
    · obtain ⟨hlen, hpd⟩ := h.multPD m hm wv hwv
      rw [hlen]; exact hpd
  S4_nn := by
    intro w1 w2 w3 w4 n1 n2 n3 n4 c12 c13 c14 c23 c24 c34
    show 0 ≤ sosFam p c 4 [⟪w1, w2⟫, ⟪w1, w3⟫, ⟪w1, w4⟫, ⟪w2, w3⟫, ⟪w2, w4⟫, ⟪w3, w4⟫]
    refine sosFam_nonneg p c 4 [⟪w1, w2⟫, ⟪w1, w3⟫, ⟪w1, w4⟫, ⟪w2, w3⟫, ⟪w2, w4⟫,
        ⟪w3, w4⟫] fun m hm hf wv hwv => ⟨?_, ?_⟩
    · set x : Fin 6 → ℝ := ![⟪w1, w2⟫, ⟪w1, w3⟫, ⟪w1, w4⟫, ⟪w2, w3⟫, ⟪w2, w4⟫, ⟪w3, w4⟫] with hx
      rw [show [⟪w1, w2⟫, ⟪w1, w3⟫, ⟪w1, w4⟫, ⟪w2, w3⟫, ⟪w2, w4⟫, ⟪w3, w4⟫] =
          [x 0, x 1, x 2, x 3, x 4, x 5] from rfl, pev4_eq]
      exact weight_nonneg_of allowed4 _ (allowed4_nonneg w1 w2 w3 w4 n1 n2 n3 n4 c12 c13
        c14 c23 c24 c34) _
        (h.w4 m hm hf wv hwv)
    · obtain ⟨hlen, hpd⟩ := h.multPD m hm wv hwv
      rw [hlen]; exact hpd
  p_nn := fun x => pW_nonneg x
  lam_nn := by show (0 : ℝ) ≤ (c.lamW : ℝ); exact_mod_cast h.lam
  V_ge := by
    show -48 * c.toBlocks.b 0 + 24 * ((l1 (r1P p c) : ℚ) : ℝ) + 276 * ((eps2 p c : ℚ) : ℝ) +
      2024 * ((eps3 p c : ℚ) : ℝ) + 10626 * ((eps4 p c : ℚ) : ℝ) ≤ ((c.vcert : ℚ) : ℝ)
    rw [toBlocks_b]
    exact_mod_cast h.vb

/-- Positive definiteness of the kernel blocks, as `SliceFileCheck` states it. -/
lemma posDef_scaled (B : Array (Array Int)) (n : Nat) (h : BlockPD B n) (d : ℚ) (hd : 0 < d) :
    (Matrix.of fun i j : Fin n => (symEntry B i.val j.val : ℝ) * (d : ℝ)).PosDef := by
  have hpd := posDef_of_domTest (symMat B n) (symMat_symm B n) h
  have hs := hpd.smul (a := (d : ℝ)) (by exact_mod_cast hd)
  convert hs using 1
  ext i j
  simp [symMat, mul_comm]


theorem fileCheck_of_coeff {prog cert : String} {phi V : ℚ} (h : SliceFileCoeff prog cert phi V) :
    ∃ V' ≤ V, SliceFileCheck prog cert phi V' := by
  obtain ⟨p, c, hp, hc, hphi, hV, hk⟩ := h
  refine ⟨c.vcert, hV, p, c, hp, hc, hphi, rfl, fun l hl => ?_, ?_, _, _, _, _, sem_of_coeff p c hk⟩
  · exact posDef_scaled _ _ (hk.kerPD l hl) c.den (den_pos c)
  · exact posDef_scaled _ _ hk.trivPD c.den (den_pos c)

end D4Packing.Capture.Files
