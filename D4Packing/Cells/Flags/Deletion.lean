/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cells.Flags.AverageFacts

/-!
# Lemma 2.6: the matrix of a face and its vector `z`

For a face `T` with `ℓ` sites `v : ι → ℝ⁴` at mutual distances at least `2`, affinely
independent, with circumcenter `q` in its affine span and squared circumradius `s < 2`: the
matrix `Δ` with zero diagonal and entries `|vᵢ − vⱼ|²/4 − 1`, `M = I − Δ`, `z = M⁻¹ 1`, and the
first claims of Lemma 2.6: `M` is positive definite, `Σ zᵢ = N_s`, the barycentric coordinates
of the circumcenter are `zᵢ/N_s`, `z ≥ 1` entrywise, and every `zⱼ ≤ 1 + E_s/2`. The deletion
inequalities are in `DeletionIneq`.
-/

namespace D4Packing.CellBounds

open Matrix Finset

/-- The Euclidean space `ℝ⁴`. -/
abbrev V4 := EuclideanSpace ℝ (Fin 4)

section Defs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix `Δ` of Lemma 2.6: zero diagonal, `Δᵢⱼ = |vᵢ − vⱼ|²/4 − 1`. -/
noncomputable def D0 (v : ι → V4) : Matrix ι ι ℝ :=
  fun i j => if i = j then 0 else ‖v i - v j‖ ^ 2 / 4 - 1

/-- `M = I − Δ`. -/
noncomputable def Mmat (v : ι → V4) : Matrix ι ι ℝ := 1 - D0 v

/-- `z = M⁻¹ 1`. -/
noncomputable def zvec (v : ι → V4) : ι → ℝ := (Mmat v)⁻¹ *ᵥ (fun _ => 1)

end Defs

/-- `N_s = 2/(2 − s)` (Section 2.4). -/
noncomputable def Nval (s : ℝ) : ℝ := 2 / (2 - s)
/-- `E_s = N_s − ℓ` for a face with `ℓ` sites. -/
noncomputable def Eval (s : ℝ) (m : ℕ) : ℝ := Nval s - m
/-- The value `χ = E_s/(2 + E_s)` of a face with `ℓ` sites and squared circumradius `s`. -/
noncomputable def xval (s : ℝ) (m : ℕ) : ℝ := Eval s m / (2 + Eval s m)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A face: sites at mutual distances at least `2`, affinely independent, with circumcenter `q` in
their affine span and squared circumradius `s < 2`. -/
structure Face (v : ι → V4) (q : V4) (s : ℝ) : Prop where
  /-- The sites are at mutual distances at least `2`. -/
  sep : ∀ i j, i ≠ j → 2 ≤ dist (v i) (v j)
  /-- The sites are affinely independent. -/
  indep : AffineIndependent ℝ v
  /-- The circumcenter `q` lies in their affine span. -/
  span : q ∈ affineSpan ℝ (Set.range v)
  /-- Every site is at squared distance `s` from `q`. -/
  sphere : ∀ i, ‖v i - q‖ ^ 2 = s
  /-- `s < 2`. -/
  lt2 : s < 2

omit [Fintype ι] in
theorem Mmat_apply (v : ι → V4) (i j : ι) :
    Mmat v i j = (if i = j then 1 else 0) - D0 v i j := by
  simp [Mmat, Matrix.sub_apply, Matrix.one_apply]

omit [Fintype ι] in
theorem D0_symm' (v : ι → V4) (i j : ι) : D0 v i j = D0 v j i := by
  simp only [D0]
  by_cases h : i = j
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), ← norm_neg (v j - v i), neg_sub]

omit [Fintype ι] in
theorem M_symm' (v : ι → V4) (i j : ι) : Mmat v i j = Mmat v j i := by
  simp only [Mmat_apply, D0_symm' v i j, eq_comm (a := i)]

omit [Fintype ι] in
theorem D0_nonneg {v : ι → V4} (hsep : ∀ i j, i ≠ j → 2 ≤ dist (v i) (v j)) (i j : ι) :
    0 ≤ D0 v i j := by
  simp only [D0]; split_ifs with h
  · exact le_rfl
  · have := hsep i j h; rw [dist_eq_norm] at this; nlinarith

omit [Fintype ι] in
theorem D0_diag (v : ι → V4) (i : ι) : D0 v i i = 0 := by simp [D0]

omit [Fintype ι] in
/-- `2M` is the Gram matrix of the sites about the circumcenter plus `(2 − s) 1 1ᵗ`, entrywise
(proof of Lemma 2.6). -/
theorem two_M_entry {v : ι → V4} {q : V4} {s : ℝ} (hsph : ∀ i, ‖v i - q‖ ^ 2 = s) (i j : ι) :
    2 * Mmat v i j = (2 - s) + inner ℝ (v i - q) (v j - q) := by
  rw [Mmat_apply]; simp only [D0]
  by_cases h : i = j
  · subst h; simp only [ite_true, sub_zero]
    rw [real_inner_self_eq_norm_sq, hsph]; ring
  · rw [ite_eq_right h, ite_eq_right h]
    have : v i - v j = (v i - q) - (v j - q) := by abel
    rw [this, norm_sub_sq_real, hsph i, hsph j]; ring

theorem quad_M {v : ι → V4} {q : V4} {s : ℝ} (hsph : ∀ i, ‖v i - q‖ ^ 2 = s) (c : ι → ℝ) :
    2 * (c ⬝ᵥ (Mmat v *ᵥ c)) = (2 - s) * (∑ i, c i) ^ 2 + ‖∑ i, c i • (v i - q)‖ ^ 2 := by
  have h1 : ‖∑ i, c i • (v i - q)‖ ^ 2 = ∑ i, ∑ j, c i * c j * inner ℝ (v i - q) (v j - q) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    apply sum_congr rfl; intro i _
    rw [inner_sum]; apply sum_congr rfl; intro j _
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  have h2 : (∑ i, c i) ^ 2 = ∑ i, ∑ j, c i * c j := by rw [sq, sum_mul_sum]
  have h3 : 2 * (c ⬝ᵥ (Mmat v *ᵥ c)) = ∑ i, ∑ j, 2 * (c i * Mmat v i j * c j) := by
    simp only [dotProduct, mulVec, mul_sum]
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
  rw [h3, h1, h2, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro i _
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro j _
  linear_combination (c i * c j) * two_M_entry hsph i j

omit [Fintype ι] in
theorem M_isHermitian (v : ι → V4) : (Mmat v).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial]
  exact M_symm' v j i

theorem M_posDef {v : ι → V4} {q : V4} {s : ℝ} (hF : Face v q s) : (Mmat v).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos (M_isHermitian v)
  intro c hc
  simp only [star_trivial]
  have hq := quad_M hF.sphere c
  have hs : 0 < 2 - s := by linarith [hF.lt2]
  by_contra hle; push Not at hle
  have hA : 0 ≤ (2 - s) * (∑ i, c i) ^ 2 := by positivity
  have hB : 0 ≤ ‖∑ i, c i • (v i - q)‖ ^ 2 := by positivity
  have hsum0 : ∑ i, c i = 0 := by
    have : (2 - s) * (∑ i, c i) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
  have hvec : ∑ i, c i • (v i - q) = 0 := by
    have : ‖∑ i, c i • (v i - q)‖ ^ 2 = 0 := by linarith
    simpa using this
  apply hc
  funext i
  have hw : (univ : Finset ι).weightedVSub v c = (0 : V4) := by
    rw [univ.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero c v hsum0 q,
        univ.weightedVSubOfPoint_apply]
    simpa [vsub_eq_sub] using hvec
  exact hF.indep univ c hsum0 hw i (mem_univ i)

theorem M_mul_z {v : ι → V4} {q : V4} {s : ℝ} (hF : Face v q s) :
    Mmat v *ᵥ zvec v = fun _ => 1 := by
  have hU := (M_posDef hF).isUnit
  have hdet : IsUnit (Mmat v).det := (isUnit_iff_isUnit_det _).mp hU
  simp only [zvec, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]

omit [DecidableEq ι] in
/-- The circumcenter has barycentric coordinates with respect to the sites. -/
theorem exists_bary {v : ι → V4} {q : V4} {s : ℝ} (hF : Face v q s) :
    ∃ β : ι → ℝ, ∑ i, β i = 1 ∧ q = ∑ i, β i • v i := by
  obtain ⟨w, hw, hq⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hF.span
  exact ⟨w, hw, by rw [hq, affineCombination_eq_linear_combination _ _ _ hw]⟩

theorem M_mul_bary {v : ι → V4} {q : V4} {s : ℝ} (hF : Face v q s) {β : ι → ℝ}
    (hβ1 : ∑ i, β i = 1) (hq : q = ∑ i, β i • v i) :
    Mmat v *ᵥ β = fun _ => (2 - s) / 2 := by
  funext i
  have hzero : ∑ j, β j • (v j - q) = 0 := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, hβ1, one_smul, ← hq, sub_self]
  have : 2 * (Mmat v *ᵥ β) i = 2 - s := by
    simp only [mulVec, dotProduct, mul_sum]
    calc ∑ j, 2 * (Mmat v i j * β j) = ∑ j, ((2 - s) * β j + β j * inner ℝ (v i - q)
        (v j - q)) := by
          apply sum_congr rfl; intro j _; linear_combination β j * two_M_entry hF.sphere i j
      _ = (2 - s) * ∑ j, β j + inner ℝ (v i - q) (∑ j, β j • (v j - q)) := by
          rw [sum_add_distrib, mul_sum, inner_sum]
          congr 1; apply sum_congr rfl; intro j _; rw [real_inner_smul_right]
      _ = 2 - s := by rw [hzero, inner_zero_right, hβ1]; ring
  linarith

/-- Part of Lemma 2.6: the barycentric coordinates `β` of the circumcenter are `zᵢ/N_s`. -/
theorem z_eq_bary {v : ι → V4} {q : V4} {s : ℝ} (hF : Face v q s) {β : ι → ℝ}
    (hβ1 : ∑ i, β i = 1) (hq : q = ∑ i, β i • v i) : zvec v = fun i => Nval s * β i := by
  have hs : 0 < 2 - s := by linarith [hF.lt2]
  apply (M_posDef hF).mulVec_injective
  rw [M_mul_z hF]
  have := M_mul_bary hF hβ1 hq
  funext i
  have e : (fun i => Nval s * β i) = Nval s • β := rfl
  rw [e, mulVec_smul, Pi.smul_apply, this, smul_eq_mul, Nval]
  field_simp

/-- Part of Lemma 2.6: `Σ zᵢ = N_s`. -/
theorem sum_z {v : ι → V4} {q : V4} {s : ℝ} (hF : Face v q s) : ∑ i, zvec v i = Nval s := by
  obtain ⟨β, hβ1, hq⟩ := exists_bary hF
  rw [z_eq_bary hF hβ1 hq, ← mul_sum, hβ1, mul_one]

/-- A positive definite matrix with nonpositive off-diagonal entries (a Stieltjes matrix) maps only
nonnegative vectors to nonnegative vectors; this replaces the series `z = Σ Δⁿ 1` of the proof of
Lemma 2.6. -/
theorem stieltjes {M : Matrix ι ι ℝ} (hM : M.PosDef) (hoff : ∀ i j, i ≠ j → M i j ≤ 0)
    {y : ι → ℝ} (hb : ∀ i, 0 ≤ (M *ᵥ y) i) : ∀ i, 0 ≤ y i := by
  set ym : ι → ℝ := fun i => min (y i) 0
  set yp : ι → ℝ := fun i => max (y i) 0
  have hy : y = ym + yp := by funext i; simp only [ym, yp, Pi.add_apply]; rw [min_add_max]; ring
  have h1 : ym ⬝ᵥ (M *ᵥ y) ≤ 0 := by
    apply sum_nonpos; intro i _
    exact mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _) (hb i)
  have h2 : 0 ≤ ym ⬝ᵥ (M *ᵥ yp) := by
    simp only [dotProduct, mulVec]
    apply sum_nonneg; intro i _; rw [mul_sum]; apply sum_nonneg; intro j _
    by_cases hij : i = j
    · subst hij
      rcases le_total (y i) 0 with h | h
      · simp [ym, yp, max_eq_right h]
      · simp [ym, yp, min_eq_right h]
    · have := hoff i j hij
      have hm : ym i ≤ 0 := min_le_right _ _
      have hp : 0 ≤ yp j := le_max_right _ _
      have : 0 ≤ M i j * yp j * -1 := by nlinarith
      nlinarith
  have h3 : ym ⬝ᵥ (M *ᵥ ym) ≤ 0 := by
    have : ym ⬝ᵥ (M *ᵥ y) = ym ⬝ᵥ (M *ᵥ ym) + ym ⬝ᵥ (M *ᵥ yp) := by
      rw [hy, mulVec_add, dotProduct_add]
    linarith
  have hym : ym = 0 := by
    by_contra hne
    have := hM.dotProduct_mulVec_pos hne
    simp only [star_trivial] at this
    linarith
  intro i
  have := congrFun hym i
  simp only [ym, Pi.zero_apply] at this
  by_contra h; push Not at h
  rw [min_eq_left h.le] at this; linarith

/-- Part of Lemma 2.6: `z ≥ 1` entrywise. -/
theorem z_ge_one {v : ι → V4} {q : V4} {s : ℝ} (hF : Face v q s) (i : ι) : 1 ≤ zvec v i := by
  have hz0 : ∀ i, 0 ≤ zvec v i := by
    apply stieltjes (M_posDef hF)
    · intro i j hij
      rw [Mmat_apply, ite_eq_right hij, zero_sub, neg_nonpos]
      exact D0_nonneg hF.sep i j
    · intro i; rw [M_mul_z hF]; norm_num
  have hMz := congrFun (M_mul_z hF) i
  simp only [Mmat, Matrix.sub_mulVec, one_mulVec, Pi.sub_apply] at hMz
  have : 0 ≤ (D0 v *ᵥ zvec v) i := by
    simp only [mulVec, dotProduct]; apply sum_nonneg; intro j _
    exact mul_nonneg (D0_nonneg hF.sep i j) (hz0 j)
  linarith

theorem z_fix {v : ι → V4} {q : V4} {s : ℝ} (hF : Face v q s) (i : ι) :
    zvec v i = 1 + ∑ j, D0 v i j * zvec v j := by
  have hMz := congrFun (M_mul_z hF) i
  simp only [Mmat, Matrix.sub_mulVec, one_mulVec, Pi.sub_apply] at hMz
  simp only [mulVec, dotProduct] at hMz
  linarith

theorem Nval_pos {s : ℝ} (hs : s < 2) : 0 < Nval s := by unfold Nval; apply div_pos <;> linarith

theorem E_nonneg {v : ι → V4} {q : V4} {s : ℝ} (hF : Face v q s) : 0 ≤ Eval s (Fintype.card ι) := by
  unfold Eval
  rw [← sum_z hF]
  have : (Fintype.card ι : ℝ) = ∑ _i : ι, (1 : ℝ) := by simp
  rw [this, ← sum_sub_distrib]
  exact sum_nonneg fun i _ => by linarith [z_ge_one hF i]

/-- Every `zⱼ ≤ 1 + E_s/2` (proof of Lemma 2.6). -/
theorem z_le {v : ι → V4} {q : V4} {s : ℝ} (hF : Face v q s) (j : ι) :
    zvec v j ≤ 1 + Eval s (Fintype.card ι) / 2 := by
  classical
  obtain ⟨i, -, hi⟩ := exists_max_image (univ : Finset ι) (zvec v) ⟨j, mem_univ j⟩
  have hE : Eval s (Fintype.card ι) = ∑ k, (zvec v k - 1) := by
    unfold Eval; rw [← sum_z hF, sum_sub_distrib]; simp
  have key : zvec v i - 1 ≤ Eval s (Fintype.card ι) - (zvec v i - 1) := by
    have e1 : zvec v i - 1 = ∑ k, D0 v i k * zvec v k := by linarith [z_fix hF i]
    have s1 : ∑ k, D0 v i k * zvec v k ≤ zvec v i * ∑ k, D0 v k i := by
      rw [mul_sum]; apply sum_le_sum; intro k _
      rw [D0_symm' v i k]; nlinarith [D0_nonneg hF.sep k i, hi k (mem_univ k)]
    have s2 : zvec v i * ∑ k, D0 v k i ≤ ∑ k ∈ univ.erase i, (zvec v k - 1) := by
      rw [mul_sum, ← sum_erase_add _ _ (mem_univ i), D0_diag, mul_zero, add_zero]
      apply sum_le_sum; intro k _
      rw [z_fix hF k, add_sub_cancel_left, ← sum_erase_add _ _ (mem_univ i)]
      have : 0 ≤ ∑ l ∈ univ.erase i, D0 v k l * zvec v l := sum_nonneg fun l _ =>
        mul_nonneg (D0_nonneg hF.sep k l) (by linarith [z_ge_one hF l])
      linarith
    have s3 : ∑ k ∈ univ.erase i, (zvec v k - 1) = Eval s (Fintype.card ι) - (zvec v i - 1) := by
      rw [hE, ← sum_erase_add _ _ (mem_univ i)]; ring
    linarith
  have := hi j (mem_univ j)
  linarith

/-- `L_ℓ(χ) = 2 − s` (Section 2.4). -/
theorem Lm_xval {m : ℕ} {s : ℝ} (hs : s < 2) (hE : 0 ≤ Eval s m) : Lm m (xval s m) = 2 - s := by
  have h2 : 0 < 2 - s := by linarith
  have hN : Nval s = m + Eval s m := by unfold Eval; ring
  have hNs : Nval s * (2 - s) = 2 := by unfold Nval; field_simp
  set E := Eval s m
  have hd : 0 < 2 + E := by linarith
  have hm : (m : ℝ) - (m - 2) * (E / (2 + E)) = 2 * Nval s / (2 + E) := by
    rw [hN]; field_simp; ring
  unfold Lm xval
  rw [hm]
  have hNpos : 0 < Nval s := by unfold Nval; positivity
  rw [show 1 - E / (2 + E) = 2 / (2 + E) by field_simp; ring]
  field_simp
  linarith

end D4Packing.CellBounds
