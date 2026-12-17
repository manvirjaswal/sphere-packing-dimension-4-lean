/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib.Analysis.Real.Pi.Bounds
import D4Packing.StatementDefs
import D4Packing.Rigidity.Contraction
import D4Packing.Rigidity.Near24

/-!
# Lemma 5.8: the pole lemma

Lemma 5.8 with `S_* = 9/500`, from Theorem 5.1 and Lemma 5.9. Suppose the excesses
`a_i = s_i − 2` of the 24 points have sum at most `S_*`. By (4.1), with
`κ(s, t) = (s² + t² − 4)/(2st)`, the directions `w_i` of the points have pairwise inner products
at most `1/2 + (a_i + a_j)/4 ≤ 0.5045`, and inner products at most `κ(2.018, 2.64) < 0.661` with
the direction `z` of the last point. Lemma 5.9 with `η_i = 1.1565 a_i/4` moves each `w_i` by at
most `η ≤ 0.00520425` to a `(4,24,1/2 + 3/2000)` code; Theorem 5.1 puts that code within
`0.0405` of the roots, labeled and rotated; and some root `u` has `⟨u, z⟩ ≥ 1/√2`
(`exists_root_dot_ge`), while `0.661 + 0.00520425 + 0.0405 < 1/√2`. The lemma is stated for
coordinate vectors (`lem_stabpole`) and for points of `EuclideanSpace ℝ (Fin 4)`
(`lem_stabpole_euclidean`), and with the statement of Theorem 5.1 as the hypothesis
(`lem_stabpole_of_thm_near24`).
-/

open Matrix Finset Real

namespace D4Packing.Rigidity

/-! ### The angle bound -/

lemma arccos_half : Real.arccos (1 / 2) = π / 3 := by
  rw [← Real.cos_pi_div_three,
    Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

lemma sqrt3_lo : (1.7320508 : ℝ) < Real.sqrt 3 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

lemma sqrt3_hi : Real.sqrt 3 < (1.7320509 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

lemma dot_bounds (a b : Fin 4 → ℝ) (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) :
    -1 ≤ a ⬝ᵥ b ∧ a ⬝ᵥ b ≤ 1 := by
  have h := dot_sq_le a b
  rw [ha, hb] at h
  constructor <;> nlinarith

/-- The polynomial inequality behind `angle_bound`, with `t = 1.1565 y` and `s ≤ √3`. -/
lemma angle_poly (y s t : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 0.0045) (hs : 1.7320508 ≤ s)
    (ht : t = 1.1565 * y) :
    1 / 2 + y ≤ 1 / 2 * (1 - t ^ 2 / 2) + s / 2 * (t - t ^ 3 / 6) := by
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have ht1 : t ≤ 0.01 := by rw [ht]; linarith
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have ht3 : 0 ≤ t - t ^ 3 / 6 := by
    nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht2), pow_nonneg ht0 3]
  have h1 : (1.7320508 : ℝ) / 2 * (t - t ^ 3 / 6) ≤ s / 2 * (t - t ^ 3 / 6) :=
    mul_le_mul_of_nonneg_right (by linarith) ht3
  have hy2 : y ^ 2 ≤ 0.0045 ^ 2 := by nlinarith
  have hb : (0 : ℝ) ≤ (1.7320508 / 2 * 1.1565 - 1)
      - 1.1565 ^ 2 * y / 4
      - 1.7320508 / 2 * 1.1565 ^ 3 * y ^ 2 / 6 := by
    norm_num at hy2 ⊢
    linarith
  have h2 := mul_nonneg hy0 hb
  rw [ht] at h1 ⊢
  linarith

/-- The angle bound of the proof of Lemma 5.8: `arccos x ≥ π/3 − θ` whenever `x ≤ 0.5045`, `θ ≥ 0`
and `θ ≥ 1.1565 (x − 1/2)`. The paper bounds `π/3 − arccos x = arcsin x − arcsin (1/2)` by the mean
of the derivatives of `arcsin` at the ends of `[1/2, 0.5045]`; here the same inequality follows
from `cos t ≥ 1 − t²/2` and `sin t ≥ t − t³/6`. -/
lemma angle_bound (x θ : ℝ) (hx : x ≤ 0.5045) (hθ0 : 0 ≤ θ)
    (hθ : 1.1565 * (x - 1 / 2) ≤ θ) : π / 3 - θ ≤ Real.arccos x := by
  have hπ := Real.pi_gt_three
  rcases le_or_gt x (1 / 2) with h | h
  · have h1 := Real.arccos_le_arccos h
    rw [arccos_half] at h1
    linarith
  · have hy0 : 0 ≤ x - 1 / 2 := by linarith
    have hy1 : x - 1 / 2 ≤ 0.0045 := by linarith
    have ht0 : 0 < 1.1565 * (x - 1 / 2) := by
      have : 0 < x - 1 / 2 := by linarith
      positivity
    have ht1 : 1.1565 * (x - 1 / 2) ≤ 0.01 := by linarith
    have hpoly := angle_poly (x - 1 / 2) (Real.sqrt 3) _ hy0 hy1 sqrt3_lo.le rfl
    have hcos := Real.one_sub_sq_div_two_le_cos (x := 1.1565 * (x - 1 / 2))
    have hsin := Real.sin_gt_sub_cube ht0
    have hs0 : 0 ≤ Real.sqrt 3 / 2 := by positivity
    have hsin' := mul_le_mul_of_nonneg_left hsin.le hs0
    have key : x ≤ Real.cos (π / 3 - 1.1565 * (x - 1 / 2)) := by
      rw [Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
      linarith
    have h1 := Real.arccos_le_arccos key
    rw [Real.arccos_cos (by linarith) (by linarith)] at h1
    linarith

/-! ### Norms and the function `κ` -/

/-- The Euclidean norm of a vector of `ℝ⁴`. -/
noncomputable def nrm (v : Fin 4 → ℝ) : ℝ := Real.sqrt (v ⬝ᵥ v)

lemma nrm_sq (v : Fin 4 → ℝ) : nrm v ^ 2 = v ⬝ᵥ v := Real.sq_sqrt (dot_self_nonneg v)

lemma four_le_of_nrm (v : Fin 4 → ℝ) (h : 2 ≤ nrm v) : 4 ≤ v ⬝ᵥ v := by
  rw [← nrm_sq]
  nlinarith

lemma sub_dot_self (a b : Fin 4 → ℝ) :
    (a - b) ⬝ᵥ (a - b) = a ⬝ᵥ a - 2 * (a ⬝ᵥ b) + b ⬝ᵥ b := by
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm b a]
  ring

lemma inv_mul_le (a b d c : ℝ) (ha : 0 < a) (hb : 0 < b) (h : d ≤ c * (a * b)) :
    a⁻¹ * (b⁻¹ * d) ≤ c := by
  rw [← mul_assoc, ← mul_inv, inv_mul_le_iff₀ (mul_pos ha hb)]
  linarith

/-- `κ(s, t) ≤ 1/2 + (s + t − 4)/4` for `s, t ≥ 2`, cleared of denominators. -/
lemma kappa_affine (s t : ℝ) (hs : 2 ≤ s) (ht : 2 ≤ t) :
    (s ^ 2 + t ^ 2 - 4) / 2 ≤ (1 / 2 + ((s - 2) + (t - 2)) / 4) * (s * t) := by
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht))
    (by linarith : (0 : ℝ) ≤ s + t + 2)
  nlinarith

/-- `κ(s, t) ≤ 0.661` on `[2, 2.018] × [2, 2.64]`, cleared of denominators. -/
lemma kappa_box (s t : ℝ) (hs0 : 2 ≤ s) (hs1 : s ≤ 2.018) (ht0 : 2 ≤ t)
    (ht1 : t ≤ 2.64) : (s ^ 2 + t ^ 2 - 4) / 2 ≤ 0.661 * (s * t) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hs0) (sub_nonneg.mpr hs1),
    mul_nonneg (sub_nonneg.mpr ht0) (sub_nonneg.mpr ht1),
    mul_nonneg (sub_nonneg.mpr hs0) (sub_nonneg.mpr ht0),
    mul_nonneg (sub_nonneg.mpr hs0) (sub_nonneg.mpr ht1),
    mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr ht0),
    mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr ht1)]

/-! ### The lemma -/

/-- Lemma 5.8 for coordinate vectors, from the statement of Theorem 5.1 (`h51`). -/
theorem lem_stabpole_of_thm_near24 (h51 : ThmNear24)
    (y : Fin 24 → Fin 4 → ℝ) (p : Fin 4 → ℝ)
    (hs : ∀ i, 2 ≤ nrm (y i))
    (hp : 2 ≤ nrm p ∧ nrm p ≤ 2.64)
    (hd : ∀ i j, i ≠ j → 2 ≤ nrm (y i - y j))
    (hdp : ∀ i, 2 ≤ nrm (y i - p)) :
    9 / 500 < ∑ i, (nrm (y i) - 2) := by
  by_contra hcon
  replace hcon : ∑ i, (nrm (y i) - 2) ≤ 0.018 := (not_lt.mp hcon).trans (by norm_num)
  have hπ := Real.pi_gt_three
  have hπ2 : π < 22 / 7 := lt_trans Real.pi_lt_d4 (by norm_num)
  set s : Fin 24 → ℝ := fun i => nrm (y i) with hsd
  set t : ℝ := nrm p with htd
  have hs2 : ∀ i, 2 ≤ s i := fun i => hs i
  have hspos : ∀ i, 0 < s i := fun i => by linarith [hs2 i]
  have htpos : 0 < t := by linarith [hp.1]
  have hf0 : ∀ i, 0 ≤ s i - 2 := fun i => by linarith [hs2 i]
  have hone : ∀ i, s i - 2 ≤ 0.018 := fun i =>
    le_trans (Finset.single_le_sum (f := fun i => s i - 2) (fun j _ => hf0 j) (Finset.mem_univ i))
      hcon
  have htwo : ∀ i j, i ≠ j → (s i - 2) + (s j - 2) ≤ 0.018 := by
    intro i j hij
    have h1 : ∑ l ∈ ({i, j} : Finset (Fin 24)), (s l - 2) ≤ ∑ l, (s l - 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun l _ _ => hf0 l)
    rw [Finset.sum_pair hij] at h1
    linarith
  -- the directions `w_i` of the points and `z` of the last one
  set w : Fin 24 → Fin 4 → ℝ := fun i => (s i)⁻¹ • y i with hwd
  set zz : Fin 4 → ℝ := t⁻¹ • p with hzd
  have hww : ∀ i j, w i ⬝ᵥ w j = (s i)⁻¹ * ((s j)⁻¹ * (y i ⬝ᵥ y j)) := by
    intro i j
    simp only [hwd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hwz : ∀ i, w i ⬝ᵥ zz = (s i)⁻¹ * (t⁻¹ * (y i ⬝ᵥ p)) := by
    intro i
    simp only [hwd, hzd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hw : ∀ i, w i ⬝ᵥ w i = 1 := by
    intro i
    rw [hww, ← nrm_sq (y i)]
    have := (hspos i).ne'
    show (s i)⁻¹ * ((s i)⁻¹ * s i ^ 2) = 1
    field_simp
  have hz : zz ⬝ᵥ zz = 1 := by
    simp only [hzd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← nrm_sq p]
    have := htpos.ne'
    show t⁻¹ * (t⁻¹ * t ^ 2) = 1
    field_simp
  have hyy : ∀ i j, i ≠ j → y i ⬝ᵥ y j ≤ (s i ^ 2 + s j ^ 2 - 4) / 2 := by
    intro i j hij
    have h1 := four_le_of_nrm _ (hd i j hij)
    rw [sub_dot_self, ← nrm_sq (y i), ← nrm_sq (y j)] at h1
    show y i ⬝ᵥ y j ≤ (nrm (y i) ^ 2 + nrm (y j) ^ 2 - 4) / 2
    linarith
  have hyp : ∀ i, y i ⬝ᵥ p ≤ (s i ^ 2 + t ^ 2 - 4) / 2 := by
    intro i
    have h1 := four_le_of_nrm _ (hdp i)
    rw [sub_dot_self, ← nrm_sq (y i), ← nrm_sq p] at h1
    show y i ⬝ᵥ p ≤ (nrm (y i) ^ 2 + nrm p ^ 2 - 4) / 2
    linarith
  -- by (4.1), `x_ij ≤ 1/2 + (a_i + a_j)/4 ≤ 0.5045` and `⟨w_i, z⟩ ≤ κ(2.018, 2.64) < 0.661`
  have hxa : ∀ i j, i ≠ j → w i ⬝ᵥ w j ≤ 1 / 2 + ((s i - 2) + (s j - 2)) / 4 := by
    intro i j hij
    rw [hww]
    exact inv_mul_le _ _ _ _ (hspos i) (hspos j)
      (le_trans (hyy i j hij) (kappa_affine _ _ (hs2 i) (hs2 j)))
  have hx : ∀ i j, i ≠ j → w i ⬝ᵥ w j ≤ 0.5045 := by
    intro i j hij
    have h1 := hxa i j hij
    have h2 := htwo i j hij
    norm_num at h1 h2 ⊢
    linarith
  have hzw : ∀ i, w i ⬝ᵥ zz ≤ 0.661 := by
    intro i
    rw [hwz]
    exact inv_mul_le _ _ _ _ (hspos i) htpos
      (le_trans (hyp i) (kappa_box _ _ (hs2 i) (by linarith [hone i]) hp.1 hp.2))
  -- the numbers `η_i = 1.1565 a_i / 4`, with sum `η ≤ 0.00520425`
  set η : Fin 24 → ℝ := fun i => 1.1565 * (s i - 2) / 4 with hηd
  have hη0 : ∀ i, 0 ≤ η i := fun i => by
    simp only [hηd]
    have := hf0 i
    positivity
  have hηsum : ∑ i, η i = 1.1565 / 4 * ∑ i, (s i - 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [hηd]; ring
  set Z : ℝ := ∑ i, η i with hZd
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun i _ => hη0 i
  have hZ1 : Z ≤ 0.00520425 := by
    rw [hηsum]
    have h3 := mul_le_mul_of_nonneg_left hcon (by norm_num : (0 : ℝ) ≤ 1.1565 / 4)
    norm_num at h3 ⊢
    linarith
  have hden : 0 < 1 + Z / π := by
    have := div_nonneg hZ0 Real.pi_pos.le
    linarith
  -- Lemma 5.9 moves the points through angles at most `η`
  have hinj : Function.Injective w := by
    intro i j hij
    by_contra hne
    have h := hx i j hne
    rw [hij, hw j] at h
    norm_num at h
  obtain ⟨w', hw', hang, hmove⟩ := lem_contraction 4 24 (by norm_num) w hw hinj η hη0
  -- the moved code is a `(4, 24, 1/2 + 3/2000)` code
  have hcap' : ∀ i j, i ≠ j → w' i ⬝ᵥ w' j ≤ 1 / 2 + 3 / 2000 := by
    intro i j hij
    have h1 := hang i j hij
    have h4 : 1.1565 * (w i ⬝ᵥ w j - 1 / 2) ≤ η i + η j := by
      simp only [hηd]
      linarith [hxa i j hij]
    have h2 : π / 3 - (η i + η j) ≤ Real.arccos (w i ⬝ᵥ w j) :=
      angle_bound _ _ (hx i j hij) (add_nonneg (hη0 i) (hη0 j)) h4
    have h5 : π / 3 / (1 + Z / π) ≤ Real.arccos (w' i ⬝ᵥ w' j) := by
      refine le_trans ?_ h1
      apply div_le_div_of_nonneg_right _ hden.le
      linarith
    have h6 : π / 3 - 0.001732 ≤ π / 3 / (1 + Z / π) := by
      rw [le_div_iff₀ hden]
      have e : (π / 3 - 0.001732) * (1 + Z / π)
          = π / 3 - 0.001732 + Z / 3 - 0.001732 * (Z / π) := by
        field_simp
        ring
      have hq := div_nonneg hZ0 Real.pi_pos.le
      have e2 : π * (Z / π) = Z := by field_simp
      have hzp : Z ≤ 22 / 7 * (Z / π) := by nlinarith [mul_nonneg hq (sub_nonneg.mpr hπ2.le)]
      rw [e]
      linarith
    obtain ⟨hlo, hhi⟩ := dot_bounds (w' i) (w' j) (hw' i) (hw' j)
    have h7 : w' i ⬝ᵥ w' j ≤ Real.cos (π / 3 / (1 + Z / π)) := by
      rw [← Real.cos_arccos hlo hhi]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (Real.arccos_le_pi _) h5
    have h8 : Real.cos (π / 3 / (1 + Z / π)) ≤ Real.cos (π / 3 - 0.001732) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith)
        (le_trans h5 (Real.arccos_le_pi _)) h6
    have h9 : Real.cos (π / 3 - 0.001732) ≤ 1 / 2 + 3 / 2000 := by
      rw [Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
      have c1 := Real.cos_le_one (0.001732 : ℝ)
      have c2 := Real.sin_le (by norm_num : (0 : ℝ) ≤ 0.001732)
      have c3 := sqrt3_hi
      have c4 := Real.sqrt_nonneg 3
      have c5 : Real.sqrt 3 / 2 * Real.sin 0.001732 ≤ Real.sqrt 3 / 2 * 0.001732 :=
        mul_le_mul_of_nonneg_left c2 (by positivity)
      linarith
    linarith
  -- a chord is shorter than its arc: each point moves by at most `η`
  have hmv : ∀ i, (w i - w' i) ⬝ᵥ (w i - w' i) ≤ Z ^ 2 := by
    intro i
    obtain ⟨hlo, hhi⟩ := dot_bounds (w i) (w' i) (hw i) (hw' i)
    have h2 : Real.cos Z ≤ w i ⬝ᵥ w' i := by
      rw [← Real.cos_arccos hlo hhi]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) (by linarith) (hmove i)
    have h3 := Real.one_sub_sq_div_two_le_cos (x := Z)
    have h4 : (w i - w' i) ⬝ᵥ (w i - w' i) = 2 - 2 * (w i ⬝ᵥ w' i) := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hw i, hw' i,
        dotProduct_comm (w' i) (w i)]
      ring
    linarith
  -- Theorem 5.1 at `ε = 3/2000`: the moved points are matched to rotated roots within 0.0405
  obtain ⟨σ, Q, hQ, hE'⟩ :=
    thm_near24_matrix h51 (3 / 2000) w' (by norm_num) le_rfl hw' hcap'
  have hE : labErr w' σ Q ≤ 0.0405 ^ 2 := hE'.trans (by norm_num)
  have hnear : ∀ i, (w' i - Q *ᵥ u (σ i)) ⬝ᵥ (w' i - Q *ᵥ u (σ i)) ≤ 0.0405 ^ 2 := fun i =>
    le_trans (Finset.single_le_sum
      (f := fun i => (w' i - Q *ᵥ u (σ i)) ⬝ᵥ (w' i - Q *ᵥ u (σ i)))
      (fun j _ => dot_self_nonneg _) (Finset.mem_univ i)) hE
  -- the root cover, for the pole in the coordinates of the roots
  have hzq : (Qᵀ *ᵥ zz) ⬝ᵥ (Qᵀ *ᵥ zz) = 1 := (orthT_dot Q hQ zz zz).trans hz
  obtain ⟨k, hk0, hk⟩ := exists_root_dot_ge (Qᵀ *ᵥ zz) hzq
  have hσk : σ (σ.symm k) = k := σ.apply_symm_apply k
  have hnk := hnear (σ.symm k)
  rw [hσk] at hnk
  -- `⟨v_i, z⟩ ≤ ⟨w_i, z⟩ + |w_i − w'_i| + |w'_i − v_i|`
  have hcs1 : -Z ≤ (w (σ.symm k) - w' (σ.symm k)) ⬝ᵥ zz := by
    have h := dot_sq_le (w (σ.symm k) - w' (σ.symm k)) zz
    rw [hz, mul_one] at h
    exact (abs_le_of_sq_le_sq' (h.trans (hmv _)) hZ0).1
  have hcs2 : -0.0405 ≤ (w' (σ.symm k) - Q *ᵥ u k) ⬝ᵥ zz := by
    have h := dot_sq_le (w' (σ.symm k) - Q *ᵥ u k) zz
    rw [hz, mul_one] at h
    exact (abs_le_of_sq_le_sq' (h.trans hnk) (by norm_num)).1
  have hv : (Q *ᵥ u k) ⬝ᵥ zz = u k ⬝ᵥ (Qᵀ *ᵥ zz) := mulVec_dot Q (u k) zz
  have hsplit : (Q *ᵥ u k) ⬝ᵥ zz = w (σ.symm k) ⬝ᵥ zz
      - (w (σ.symm k) - w' (σ.symm k)) ⬝ᵥ zz - (w' (σ.symm k) - Q *ᵥ u k) ⬝ᵥ zz := by
    simp only [sub_dotProduct]
    ring
  have hup : u k ⬝ᵥ (Qᵀ *ᵥ zz) ≤ 0.70670425 := by
    rw [← hv, hsplit]
    linarith [hzw (σ.symm k)]
  nlinarith [mul_nonneg hk0 (sub_nonneg.mpr hup)]

/-- **Lemma 5.8.** Let 24 points of `ℝ⁴` have norms `s_1, …, s_24 ≥ 2` and one more point have
norm `s_25 ∈ [2, 2.64]`, all at mutual distances at least `2`. Then `Σ_{i≤24} (s_i − 2) > S_*`.
(Here `S_* = 9/500`, the points are `y i` and `p`, and Proposition 5.2 and Proposition 5.3 are the
hypotheses `h52` and `h53`.) -/
theorem lem_stabpole (h52 : ThmK5015) (h53 : PropCapture)
    (y : Fin 24 → Fin 4 → ℝ) (p : Fin 4 → ℝ)
    (hs : ∀ i, 2 ≤ nrm (y i))
    (hp : 2 ≤ nrm p ∧ nrm p ≤ 2.64)
    (hd : ∀ i j, i ≠ j → 2 ≤ nrm (y i - y j))
    (hdp : ∀ i, 2 ≤ nrm (y i - p)) :
    9 / 500 < ∑ i, (nrm (y i) - 2) :=
  lem_stabpole_of_thm_near24 (thm_near24 h52 h53) y p hs hp hd hdp

/-- Lemma 5.8 for points of `EuclideanSpace ℝ (Fin 4)`, with its norm and distance. -/
theorem lem_stabpole_euclidean (h52 : ThmK5015) (h53 : PropCapture)
    (y : Fin 24 → EuclideanSpace ℝ (Fin 4)) (p : EuclideanSpace ℝ (Fin 4))
    (hs : ∀ i, 2 ≤ ‖y i‖)
    (hp : 2 ≤ ‖p‖ ∧ ‖p‖ ≤ 2.64)
    (hd : ∀ i j, i ≠ j → 2 ≤ dist (y i) (y j))
    (hdp : ∀ i, 2 ≤ dist (y i) p) :
    9 / 500 < ∑ i, (‖y i‖ - 2) := by
  have hn : ∀ v : EuclideanSpace ℝ (Fin 4), ‖v‖ = nrm (fun a => v a) := by
    intro v
    rw [EuclideanSpace.norm_eq, nrm]
    congr 1
    simp only [dotProduct, Real.norm_eq_abs, sq_abs]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hdist : ∀ v v' : EuclideanSpace ℝ (Fin 4),
      dist v v' = nrm ((fun a => v a) - (fun a => v' a)) := by
    intro v v'
    rw [dist_eq_norm, hn]
    rfl
  have h := lem_stabpole h52 h53 (fun i a => y i a) (fun a => p a)
    (fun i => by rw [← hn]; exact hs i) (by rw [← hn]; exact hp)
    (fun i j hij => by rw [← hdist]; exact hd i j hij)
    (fun i => by rw [← hdist]; exact hdp i)
  simp only [← hn] at h
  exact h

end D4Packing.Rigidity
