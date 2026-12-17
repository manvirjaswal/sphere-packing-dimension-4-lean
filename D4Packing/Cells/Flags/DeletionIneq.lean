/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib.Geometry.Euclidean.Projection
import D4Packing.Cells.Flags.Deletion

/-!
# Lemma 2.6: deleting a site

Deleting a site of a face leaves a face, whose circumcenter is the foot of the circumcenter on the
span of the remaining sites. With `z'` the vector of the smaller face and `γ` the removed column of
`Δ`, `E_s − E' = zᵢ − 1 + zᵢ γᵗz'`; from it follow `χᵢ ≤ χ` and the inequalities (2.3), which
complete Lemma 2.6 (`lem_deletion`).
-/

namespace D4Packing.CellBounds

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The face with the site `i` deleted. -/
def del (v : ι → V4) (i : ι) : {j // j ≠ i} → V4 := fun j => v j

omit [Fintype ι] in
theorem D0_del (v : ι → V4) (i : ι) (j k : {j // j ≠ i}) : D0 (del v i) j k = D0 v j k := by
  simp only [D0, del, Subtype.ext_iff]

omit [Fintype ι] in
theorem Mmat_del (v : ι → V4) (i : ι) (j k : {j // j ≠ i}) : Mmat (del v i) j k = Mmat v j k := by
  simp only [Mmat_apply, D0_del, Subtype.ext_iff]

open EuclideanGeometry in
omit [Fintype ι] [DecidableEq ι] in
/-- Deleting a site of a face leaves a face: its circumcenter is the orthogonal projection `q'` of
`q` onto the span of the remaining sites, and its squared circumradius is `s − |q − q'|² ≤ s`. -/
theorem face_del {v : ι → V4} {q : V4} {s : ℝ} (hF : Face v q s) (i : ι)
    [Nonempty {j // j ≠ i}] : ∃ q' s', s' ≤ s ∧ Face (del v i) q' s' := by
  set A := affineSpan ℝ (Set.range (del v i))
  have : Nonempty A := by
    obtain ⟨j⟩ := ‹Nonempty {j // j ≠ i}›
    exact ⟨⟨del v i j, subset_affineSpan ℝ _ ⟨j, rfl⟩⟩⟩
  set q' : V4 := (EuclideanGeometry.orthogonalProjection A q : V4)
  refine ⟨q', s - dist q q' ^ 2, by nlinarith [sq_nonneg (dist q q')], ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j k hjk; exact hF.sep j k (fun h => hjk (Subtype.ext h))
  · exact hF.indep.comp_embedding ⟨Subtype.val, Subtype.val_injective⟩
  · exact EuclideanGeometry.orthogonalProjection_mem q
  · intro j
    have hj : del v i j ∈ A := subset_affineSpan ℝ _ ⟨j, rfl⟩
    have := dist_sq_eq_dist_orthogonalProjection_sq_add_dist_orthogonalProjection_sq q hj
    rw [← dist_eq_norm, ← hF.sphere j, ← dist_eq_norm]
    change dist (v j) q * dist (v j) q = _ at this
    nlinarith
  · nlinarith [sq_nonneg (dist q q'), hF.lt2]

theorem E_eq_sum {v : ι → V4} {q : V4} {s : ℝ} (hF : Face v q s) :
    Eval s (Fintype.card ι) = ∑ j, (zvec v j - 1) := by
  unfold Eval; rw [← sum_z hF, sum_sub_distrib]; simp

/-- The restriction of `z` to the indices `j ≠ i` is `z' + zᵢ(M')⁻¹γ`, with `γ` the removed column
of `Δ` (proof of Lemma 2.6); summed over `j`, `Σ_{j≠i} zⱼ = Σ z' + zᵢ γᵗz'`. -/
theorem sum_restrict {v : ι → V4} {q : V4} {s : ℝ} (hF : Face v q s) (i : ι) {q' : V4} {s' : ℝ}
    (hF' : Face (del v i) q' s') :
    ∑ j : {j // j ≠ i}, zvec v j =
      ∑ k, zvec (del v i) k + zvec v i * ∑ k : {j // j ≠ i}, zvec (del v i) k * D0 v k i := by
  set w : {j // j ≠ i} → ℝ := fun j => zvec v j
  set z' := zvec (del v i)
  -- `M'` maps the restriction of `z` to `1 + zᵢ γ`
  have hMw : ∀ j : {j // j ≠ i}, (Mmat (del v i) *ᵥ w) j = 1 + zvec v i * D0 v j i := by
    intro j
    have h := congrFun (M_mul_z hF) j
    simp only [mulVec, dotProduct] at h ⊢
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i] at h
    rw [Mmat_apply, ite_eq_right j.2, zero_sub] at h
    simp only [Mmat_del]
    linarith
  have hM'z' : ∀ k, (Mmat (del v i) *ᵥ z') k = 1 := fun k => congrFun (M_mul_z hF') k
  calc ∑ j, w j = ∑ j, (Mmat (del v i) *ᵥ z') j * w j := by simp [hM'z']
    _ = ∑ k, z' k * (Mmat (del v i) *ᵥ w) k := by
        simp only [mulVec, dotProduct, sum_mul, mul_sum]
        rw [sum_comm]; apply sum_congr rfl; intro k _; apply sum_congr rfl; intro j _
        rw [M_symm' (del v i) j k]; ring
    _ = ∑ k, z' k + zvec v i * ∑ k, z' k * D0 v k i := by
        simp only [hMw, mul_add, mul_one, sum_add_distrib, mul_sum]
        congr 1; apply sum_congr rfl; intro k _; ring

theorem card_del (i : ι) : Fintype.card {j // j ≠ i} = Fintype.card ι - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-- `E_s − E' = zᵢ − 1 + zᵢ γᵗz'` (proof of Lemma 2.6). -/
theorem E_diff {v : ι → V4} {q : V4} {s : ℝ} (hF : Face v q s) (i : ι) {q' : V4} {s' : ℝ}
    (hF' : Face (del v i) q' s') :
    Eval s (Fintype.card ι) - Eval s' (Fintype.card {j // j ≠ i}) =
      zvec v i - 1 + zvec v i * ∑ k : {j // j ≠ i}, zvec (del v i) k * D0 v k i := by
  rw [E_eq_sum hF, E_eq_sum hF', Fintype.sum_eq_add_sum_subtype_ne _ i]
  have := sum_restrict hF i hF'
  simp only [sum_sub_distrib] at *
  linarith

theorem xval_mono {E E' : ℝ} (h0 : 0 ≤ E') (h : E' ≤ E) : E' / (2 + E') ≤ E / (2 + E) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

theorem xval_nonneg {s : ℝ} {m : ℕ} (h : 0 ≤ Eval s m) : 0 ≤ xval s m := by
  unfold xval; positivity

/-- **Lemma 2.6.** Let `T` be a face with `ℓ ≥ 3` sites `v₁, …, v_ℓ`, squared circumradius
`s < 2` and value `χ`. Let `Δ` be the symmetric matrix with zero diagonal and
`Δᵢⱼ = |vᵢ − vⱼ|²/4 − 1`, put `M = I − Δ` and `z = M⁻¹1`. Then `Σᵢ zᵢ = N_s` and the barycentric
coordinates of the circumcenter of `T` are `zᵢ/N_s`, and `z ≥ 1` entrywise. If `χᵢ` denotes the
value of the face `T ∖ {vᵢ}`, then `χᵢ ≤ χ` and
`Σᵢ (zᵢ/N_s) χᵢ ≥ Σᵢ (zᵢ/N_s) χᵢ/(1 + χ − χᵢ) ≥ (ℓ − 2)χ/N_s = p_ℓ(χ)χ`. (Here `χ` is `x` and
`χᵢ` is `xi i`; the faces `T ∖ {vᵢ}` are given with circumcenters `q' i` and squared circumradii
`s' i`, and the last equality is stated as `(ℓ − 2)/N_s = p_ℓ(χ)`.) -/
theorem lem_deletion {v : ι → V4} {q : V4} {s : ℝ} (hF : Face v q s) (_hm : 3 ≤ Fintype.card ι)
    (q' : ι → V4) (s' : ι → ℝ) (hF' : ∀ i, Face (del v i) (q' i) (s' i)) :
    let N := Nval s
    let x := xval s (Fintype.card ι)
    let xi := fun i => xval (s' i) (Fintype.card {j // j ≠ i})
    ∑ i, zvec v i = N ∧ (∑ i, zvec v i / N = 1 ∧ q = ∑ i, (zvec v i / N) • v i) ∧
    (∀ i, 1 ≤ zvec v i) ∧ (∀ i, xi i ≤ x) ∧
    ∑ i, zvec v i / N * (xi i / (1 + x - xi i)) ≤ ∑ i, zvec v i / N * xi i ∧
    ((Fintype.card ι : ℝ) - 2) * x / N ≤ ∑ i, zvec v i / N * (xi i / (1 + x - xi i)) ∧
    ((Fintype.card ι : ℝ) - 2) / N = pm (Fintype.card ι) x := by
  intro N x xi
  have hs2 : 0 < 2 - s := by linarith [hF.lt2]
  have hN : 0 < N := Nval_pos hF.lt2
  set m := Fintype.card ι
  set E := Eval s m
  have hE0 : 0 ≤ E := E_nonneg hF
  have hE'0 : ∀ i, 0 ≤ Eval (s' i) (Fintype.card {j // j ≠ i}) := fun i => E_nonneg (hF' i)
  have hz1 := z_ge_one hF
  have hz'1 : ∀ i k, 1 ≤ zvec (del v i) k := fun i k => z_ge_one (hF' i) k
  -- `E_s − E' ≥ 0`, hence `χᵢ ≤ χ`
  have hdiff := fun i => E_diff hF i (hF' i)
  have hr : ∀ i, 0 ≤ ∑ k : {j // j ≠ i}, zvec (del v i) k * D0 v k i := fun i =>
    sum_nonneg fun k _ => mul_nonneg (by linarith [hz'1 i k]) (D0_nonneg hF.sep k i)
  have hEE' : ∀ i, Eval (s' i) (Fintype.card {j // j ≠ i}) ≤ E := by
    intro i; have := hdiff i; have := hz1 i; have := hr i; nlinarith
  have hxi : ∀ i, xi i ≤ x := fun i => xval_mono (hE'0 i) (hEE' i)
  have hxi0 : ∀ i, 0 ≤ xi i := fun i => xval_nonneg (hE'0 i)
  have hx0 : 0 ≤ x := xval_nonneg hE0
  -- the row sums `Σⱼ Δᵢⱼ`
  set rs : ι → ℝ := fun i => ∑ k, D0 v i k
  have hrs0 : ∀ i, 0 ≤ rs i := fun i => sum_nonneg fun k _ => D0_nonneg hF.sep i k
  -- `γᵗz' ≤ (1 + E'/2) Σⱼ Δᵢⱼ`, since `z' ≤ 1 + E'/2` entrywise
  have hbound : ∀ i, ∑ k : {j // j ≠ i}, zvec (del v i) k * D0 v k i ≤
      (1 + Eval (s' i) (Fintype.card {j // j ≠ i}) / 2) * rs i := by
    intro i
    have e : rs i = ∑ k : {j // j ≠ i}, D0 v i k := by
      simp only [rs]; rw [Fintype.sum_eq_add_sum_subtype_ne _ i, D0_diag, zero_add]
    rw [e, mul_sum]; apply sum_le_sum; intro k _
    rw [D0_symm' v k i]
    have := z_le (hF' i) k
    nlinarith [D0_nonneg hF.sep i k]
  -- `(2 + E_s)(χ − χᵢ) ≤ zᵢ − 1 + zᵢ Σⱼ Δᵢⱼ`
  have hstep : ∀ i, (2 + E) * (x - xi i) ≤ zvec v i - 1 + zvec v i * rs i := by
    intro i
    set E' := Eval (s' i) (Fintype.card {j // j ≠ i})
    have hd : (2 + E) * (x - xi i) = (E - E') / (1 + E' / 2) := by
      simp only [x, xi, xval]; change (2 + E) * (E / (2 + E) - E' / (2 + E')) = _
      have h1 : 2 + E ≠ 0 := by linarith
      have h2 : 2 + E' ≠ 0 := by linarith [hE'0 i]
      have h3 : 1 + E' / 2 ≠ 0 := by linarith [hE'0 i]
      field_simp; ring
    rw [hd, div_le_iff₀ (by linarith [hE'0 i])]
    have := hdiff i
    have h1 := hbound i
    have h2 : 0 ≤ zvec v i - 1 := by linarith [hz1 i]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith [hz1 i] : (0:ℝ) ≤ zvec v i), hE'0 i]
  -- summed over `i`, the right side is `2E_s`
  have hsum2 : ∑ i, (zvec v i - 1 + zvec v i * rs i) = 2 * E := by
    have h1 : ∑ i, (zvec v i - 1) = E := (E_eq_sum hF).symm
    have h2 : ∑ i, zvec v i * rs i = E := by
      simp only [rs, mul_sum]
      rw [sum_comm]
      rw [← h1]; apply sum_congr rfl; intro k _
      rw [z_fix hF k]; simp only [add_sub_cancel_left]
      apply sum_congr rfl; intro i _; rw [D0_symm' v i k]; ring
    rw [sum_add_distrib, h1, h2]; ring
  -- `χ − χᵢ ≤ Σⱼ Δᵢⱼ ≤ zᵢ − 1`, so `1 + χ − χᵢ ≤ zᵢ`
  have hterm : ∀ i, 1 + x - xi i ≤ zvec v i := by
    intro i
    have a1 : zvec v i - 1 ≤ (1 + E / 2) * rs i := by
      rw [z_fix hF i, add_sub_cancel_left, mul_sum]
      apply sum_le_sum; intro k _
      have := z_le hF k
      nlinarith [D0_nonneg hF.sep i k]
    have a2 : zvec v i * rs i ≤ (1 + E / 2) * rs i :=
      mul_le_mul_of_nonneg_right (z_le hF i) (hrs0 i)
    have a3 := hstep i
    have a4 : x - xi i ≤ rs i := by
      have : (2 + E) * (x - xi i) ≤ (2 + E) * rs i := by nlinarith
      exact le_of_mul_le_mul_left this (by linarith)
    have a5 : rs i ≤ zvec v i - 1 := by
      rw [z_fix hF i, add_sub_cancel_left]
      apply sum_le_sum; intro k _
      nlinarith [D0_nonneg hF.sep i k, hz1 k]
    linarith
  -- `Σᵢ χᵢ ≥ (ℓ − 2)χ`
  have hsumx : ((m : ℝ) - 2) * x ≤ ∑ i, xi i := by
    have h1 : ∑ i, (2 + E) * (x - xi i) ≤ 2 * E := by
      rw [← hsum2]; exact sum_le_sum fun i _ => hstep i
    rw [← mul_sum, sum_sub_distrib] at h1
    simp only [sum_const, card_univ, nsmul_eq_mul] at h1
    have hxE : x * (2 + E) = E := by
      have h1 : 2 + E ≠ 0 := by linarith
      simp only [x, xval]; exact div_mul_cancel₀ E h1
    have : (2 + E) * ((m : ℝ) * x - ∑ i, xi i) ≤ (2 + E) * (2 * x) := by nlinarith
    have := le_of_mul_le_mul_left this (by linarith)
    linarith
  obtain ⟨β, hβ1, hq⟩ := exists_bary hF
  have hzb := z_eq_bary hF hβ1 hq
  refine ⟨sum_z hF, ⟨?_, ?_⟩, hz1, hxi, ?_, ?_, ?_⟩
  · rw [← sum_div, sum_z hF]; exact div_self hN.ne'
  · rw [hq]; apply sum_congr rfl; intro i _; rw [hzb]; congr 1; field_simp; rfl
  · apply sum_le_sum; intro i _
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (by linarith [hz1 i]) hN.le)
    rw [div_le_iff₀ (by linarith [hxi i])]
    nlinarith [hxi0 i, hxi i]
  · calc ((m : ℝ) - 2) * x / N ≤ (∑ i, xi i) / N := div_le_div_of_nonneg_right hsumx hN.le
      _ = ∑ i, zvec v i / N * (xi i / zvec v i) := by
          rw [sum_div]; apply sum_congr rfl; intro i _
          have := hz1 i; field_simp
      _ ≤ ∑ i, zvec v i / N * (xi i / (1 + x - xi i)) := by
          apply sum_le_sum; intro i _
          apply mul_le_mul_of_nonneg_left _ (div_nonneg (by linarith [hz1 i]) hN.le)
          apply div_le_div_of_nonneg_left (hxi0 i) (by linarith [hxi i]) (hterm i)
  · unfold pm
    rw [Lm_xval hF.lt2 hE0]
    simp only [N, Nval]; field_simp

end D4Packing.CellBounds
