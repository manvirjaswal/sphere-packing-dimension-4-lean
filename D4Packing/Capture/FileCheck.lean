/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Capture.Weights

/-!
# The check of a level-two certificate as finite conditions on its files

`SliceCoeffCheck p c` lists the checks of a certificate of Proposition 5.7 (Section D.6), each as a
statement about the decoded program `p` and certificate `c`:
* the four cells of the pairs are `[−1, −3/4]`, `[−3/4, −1/4]`, `[−1/4, 1/4]`, `[1/4, a]`;
* every block passes the test of positive definiteness (`DomTest`): the kernel blocks `irrep λ` at
  their sizes, the blocks on pairs at sizes 9 and 8, and the multiplier blocks at their stored size,
  which equals the length of every vector;
* every multiplier weight `w` passes `WeightOK`: `w = 0` or `w = c·g` with `c ≥ 0` and `g` an
  allowed polynomial;
* `λ_Ω ≥ 0`;
* `K(∅, ∅) + 24ε̄_1 + 276ε̄_2 + 2024ε̄_3 + 10626ε̄_4 ≤ V_CERT`, where `ε̄_k` is the sum of the
  absolute values of the coefficients of the residual `r_k`, the residual on pairs taken on each
  cell in the coordinate of that cell and `ε̄_2` the largest of the four.

`sem_of_coeff` proves that these give the checks `SliceCheckSem`, and `fileCheck_of_coeff` gives the
positive definiteness that the kernel step needs (`posDef_scaled`).
-/

namespace D4Packing.Capture.Files

open MvPolynomial SA Matrix D4Packing.SlicePolynomials
open scoped RealInnerProductSpace

/-- The residual `r₁` as a polynomial in one dummy variable, whose value at `0` is `r1Q`. -/
noncomputable def r1P (p : Prog) (c : Cert) : MvPolynomial (Fin 1) ℚ :=
  -(C (ruleA2_1G c.toQ (gram1G : Fin 1 → Fin 1 → ℚ)) + sosFam p c 1 [X 0])

/-- The four cells `[−1, −3/4]`, `[−3/4, −1/4]`, `[−1/4, 1/4]`, `[1/4, a]` of the sums of squares on
pairs. -/
def cellsStd : List (ℚ × ℚ) := [(-1, -3/4), (-3/4, -1/4), (-1/4, 1/4), (1/4, 1003/2000)]

/-- The check of a level-two certificate of Proposition 5.7 on its decoded files. -/
structure SliceCoeffCheck (p : Prog) (c : Cert) : Prop where
  /-- The four cells of the pairs are the standard ones. -/
  cells : c.cells = cellsStd
  /-- The blocks of the sums of squares on pairs are positive definite. -/
  pairPD : ∀ ci, 1 ≤ ci → ci ≤ 4 → BlockPD (c.block s!"pair {ci} 1") 9 ∧
    BlockPD (c.block s!"pair {ci} 2") 8
  /-- The multiplier blocks are positive definite, of the length of their vectors. -/
  multPD : ∀ m ∈ p.mults, ∀ wv ∈ m.parts,
    wv.2.length = (c.block m.name).size ∧ BlockPD (c.block m.name) (c.block m.name).size
  /-- The weights of the multipliers on singletons are allowed. -/
  w1 : ∀ m ∈ p.mults, m.fam = 1 → ∀ wv ∈ m.parts, WeightOK allowed1 (pevP1 wv.1)
  /-- The weights of the multipliers on triples are allowed. -/
  w3 : ∀ m ∈ p.mults, m.fam = 3 → ∀ wv ∈ m.parts, WeightOK allowed3 (pevP3 wv.1)
  /-- The weights of the multipliers on quadruples are allowed. -/
  w4 : ∀ m ∈ p.mults, m.fam = 4 → ∀ wv ∈ m.parts, WeightOK allowed4 (pevP4 wv.1)
  /-- The kernel blocks `irrep λ`, `λ ≠ (0, 0)`, are positive definite. -/
  kerPD : ∀ l ∈ lamS, BlockPD (c.block s!"irrep {l.1} {l.2}") (lenL l)
  /-- The reduced trivial block `D̂` is positive definite. -/
  trivPD : BlockPD (c.block "irrep 0 0") 10
  /-- `λ_Ω ≥ 0`. -/
  lam : 0 ≤ c.lamW
  /-- `K(∅, ∅) + 24ε̄_1 + 276ε̄_2 + 2024ε̄_3 + 10626ε̄_4 ≤ V_CERT`. -/
  vb : -48 * c.toQ.b 0 + 24 * l1 (r1P p c) + 276 * eps2 p c + 2024 * eps3 p c +
      10626 * eps4 p c ≤ c.vcert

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
    first | (constructor <;> linarith) | linarith | skip
  all_goals (try constructor) <;> (try linarith) <;> (try norm_num) <;> linarith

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

/-- The check of a level-two certificate of Proposition 5.7 from the literal text of its two files:
they decode, `lo + hi = φ`, `V_CERT ≤ V`, and `SliceCoeffCheck` holds. -/
def SliceFileCoeff (prog cert : String) (phi V : ℚ) : Prop :=
  ∃ p c, decodeProg prog = some p ∧ decodeCert cert = some c ∧ c.lo + c.hi = phi ∧ c.vcert ≤ V ∧
    SliceCoeffCheck p c

theorem fileCheck_of_coeff {prog cert : String} {phi V : ℚ} (h : SliceFileCoeff prog cert phi V) :
    ∃ V' ≤ V, SliceFileCheck prog cert phi V' := by
  obtain ⟨p, c, hp, hc, hphi, hV, hk⟩ := h
  refine ⟨c.vcert, hV, p, c, hp, hc, hphi, rfl, fun l hl => ?_, ?_, _, _, _, _, sem_of_coeff p c hk⟩
  · exact posDef_scaled _ _ (hk.kerPD l hl) c.den (den_pos c)
  · exact posDef_scaled _ _ hk.trivPD c.den (den_pos c)

end D4Packing.Capture.Files
