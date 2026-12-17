/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.MeasureTheory.Integral.Pi
import D4Packing.StatementDefs

/-!
# The Gaussian measure of a cone in `ℝ⁴`

With coordinates `x₀, x₁, x₂, x₃`, the Gaussian measure `ν(S) = ∫_S exp(−|x|²) dx` of the cone
`K = {x₁ ≥ x₂ ≥ x₃ ≥ 0, x₀ ≥ x₁ + x₂ + x₃}` in `ℝ⁴` is at most `ν(ℝ⁴)/1152 = π²/1152`. The positive
orthant has `16` images under sign changes, the chamber `x₀ ≥ x₁ ≥ x₂ ≥ x₃ ≥ 0` has `24` images
under permutations of the coordinates, and the chamber contains the `3` images of `K` under `1`,
`r_α` and `r_β r_α`, where `r_α`, `r_β` are the reflections in `α = (1,−1,−1,−1)/2` and
`β = (1,−1,−1,1)/2`. These images are disjoint up to null sets, and `16 · 24 · 3 = 1152`. The
bound gives `F(0,0,0,1) ≥ 0`.
-/

namespace D4Packing.Scalar

open MeasureTheory Real Finset

/-- The space `ℝ⁴`, as functions `Fin 4 → ℝ`. -/
abbrev E4 := Fin 4 → ℝ

/-- The Gaussian density `exp(−|x|²)`. -/
noncomputable def gd (x : E4) : ℝ := Real.exp (-(∑ i, x i ^ 2))

/-- The Gaussian measure `ν(S) = ∫_S exp(−|x|²) dx`. -/
noncomputable def gν (S : Set E4) : ENNReal := ∫⁻ x in S, ENNReal.ofReal (gd x)

theorem gd_meas : Measurable gd := by unfold gd; fun_prop

theorem gν_preimage {g : E4 → E4} (hg : MeasurePreserving g volume volume) (hinv : ∀ x,
    gd (g x) = gd x)
    {S : Set E4} (hS : MeasurableSet S) : gν (g ⁻¹' S) = gν S := by
  unfold gν
  have := hg.setLIntegral_comp_preimage hS (f := fun x => ENNReal.ofReal (gd x))
    (ENNReal.measurable_ofReal.comp gd_meas)
  simp only [hinv] at this
  exact this

theorem mp_of_det {M : Matrix (Fin 4) (Fin 4) ℝ} (h : |M.det| = 1) :
    MeasurePreserving (Matrix.toLin' M) volume volume := by
  have hM : M.det ≠ 0 := by intro h0; rw [h0] at h; simp at h
  refine ⟨(LinearMap.continuous_of_finiteDimensional (Matrix.toLin' M)).measurable, ?_⟩
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hM, abs_inv, h, inv_one, ENNReal.ofReal_one,
      one_smul]

/-- Finitely many measurable sets inside `X`, disjoint up to null sets, have measures adding up to
at most `ν(X)`. -/
theorem sum_gν_le {ι : Type*} (s : Finset ι) (A : ι → Set E4) (hA : ∀ i, MeasurableSet (A i))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → volume (A i ∩ A j) = 0) {X : Set E4} (hX : MeasurableSet X)
    (hAX : ∀ i, A i ⊆ X) : ∑ i ∈ s, gν (A i) ≤ gν X := by
  set μ := volume.withDensity (fun x => ENNReal.ofReal (gd x)) with hμ
  have hac : μ ≪ volume := withDensity_absolutelyContinuous _ _
  have e : ∀ S, MeasurableSet S → gν S = μ S := fun S hS => by
    unfold gν; rw [hμ, withDensity_apply _ hS]
  rw [sum_congr rfl (fun i _ => e (A i) (hA i)), e X hX,
    ← measure_biUnion_finset₀ (fun i hi j hj hij => hac (hd i hi j hj hij)) (fun i _ =>
        (hA i).nullMeasurableSet)]
  exact measure_mono (Set.iUnion₂_subset fun i _ => hAX i)

theorem hyper_null (a : E4) (ha : a ≠ 0) : volume {x : E4 | ∑ i, a i * x i = 0} = 0 := by
  let f : E4 →ₗ[ℝ] ℝ :=
    { toFun := fun x => ∑ i, a i * x i
      map_add' := fun x y => by simp [mul_add, sum_add_distrib]
      map_smul' := fun c x => by simp [mul_sum]; apply sum_congr rfl; intro i _; ring }
  have hk : (LinearMap.ker f : Set E4) = {x : E4 | ∑ i, a i * x i = 0} := by ext x; simp [f]
  rw [← hk]
  apply Measure.addHaar_submodule
  intro htop
  have : a ∈ LinearMap.ker f := by rw [htop]; trivial
  simp only [LinearMap.mem_ker, f, LinearMap.coe_mk, AddHom.coe_mk] at this
  apply ha
  have h2 : ∑ i, a i ^ 2 = 0 := by rw [← this]; apply sum_congr rfl; intro i _; ring
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (a i))).mp h2
  funext i; simpa using this i (mem_univ i)

theorem coord_null (i : Fin 4) : volume {x : E4 | x i = 0} = 0 := by
  have := hyper_null (Pi.single i 1) (by simp)
  convert this using 2
  ext x; simp [Pi.single_apply]

theorem diff_null {i j : Fin 4} (hij : i ≠ j) : volume {x : E4 | x i = x j} = 0 := by
  have := hyper_null (Pi.single i 1 - Pi.single j 1) (by
    intro h; have := congrFun h i; simp [hij] at this)
  convert this using 2
  ext x; simp [Pi.single_apply, sub_mul, sum_sub_distrib, sub_eq_zero]

theorem gd_eq_prod (x : E4) : gd x = ∏ i, Real.exp (-(x i ^ 2)) := by
  unfold gd; rw [← Real.exp_sum, ← sum_neg_distrib]

theorem gν_univ : gν Set.univ = ENNReal.ofReal (π ^ 2) := by
  unfold gν
  rw [Measure.restrict_univ]
  have hint : Integrable (fun x : E4 => gd x) := by
    simp_rw [gd_eq_prod]
    have hi1 : Integrable (fun t : ℝ => Real.exp (-(t ^ 2))) := by
      simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
    exact Integrable.fintype_prod (ι := Fin 4) (f := fun _ (t : ℝ) => Real.exp (-(t ^ 2)))
      (μ := fun _ => volume) (fun _ => hi1)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun x =>
      (Real.exp_pos _).le)]
  congr 1
  simp_rw [gd_eq_prod]
  rw [integral_fintype_prod_volume_eq_pow (fun t : ℝ => Real.exp (-(t ^ 2)))]
  have := integral_gaussian 1
  simp only [neg_mul, one_mul, div_one] at this
  rw [this, Fintype.card_fin]
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt pi_pos.le]

/-! ## Sign changes -/

/-- The diagonal matrix of the sign change `s`. -/
noncomputable def sgnM (s : Fin 4 → Bool) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal (fun i => if s i then -1 else 1)

theorem sgnM_apply (s : Fin 4 → Bool) (x : E4) (i : Fin 4) :
    Matrix.toLin' (sgnM s) x i = if s i then -x i else x i := by
  rw [Matrix.toLin'_apply, sgnM, Matrix.mulVec_diagonal]; split_ifs <;> ring

theorem sgnM_det (s : Fin 4 → Bool) : |(sgnM s).det| = 1 := by
  rw [sgnM, Matrix.det_diagonal, Finset.abs_prod]
  apply Finset.prod_eq_one; intro i _; split_ifs <;> simp

theorem gd_sgn (s : Fin 4 → Bool) (x : E4) : gd (Matrix.toLin' (sgnM s) x) = gd x := by
  unfold gd; congr 2; apply sum_congr rfl; intro i _; rw [sgnM_apply]; split_ifs <;> ring

/-- The positive orthant. -/
def Pos : Set E4 := {x | ∀ i, 0 ≤ x i}

theorem Pos_meas : MeasurableSet Pos := by
  have : Pos = ⋂ i, {x : E4 | 0 ≤ x i} := by ext; simp [Pos]
  rw [this]; exact MeasurableSet.iInter (fun i =>
      measurableSet_le measurable_const (measurable_pi_apply i))

theorem positive_mass_bound : 16 * gν Pos ≤ gν Set.univ := by
  have hA : ∀ s, MeasurableSet ((Matrix.toLin' (sgnM s)) ⁻¹' Pos) := fun s =>
    (mp_of_det (sgnM_det s)).measurable Pos_meas
  have heq : ∀ s, gν ((Matrix.toLin' (sgnM s)) ⁻¹' Pos) = gν Pos := fun s =>
    gν_preimage (mp_of_det (sgnM_det s)) (gd_sgn s) Pos_meas
  have hsum := sum_gν_le (Finset.univ : Finset (Fin 4 → Bool)) (fun s =>
      (Matrix.toLin' (sgnM s)) ⁻¹' Pos) hA
    (fun s _ t _ hst => by
      obtain ⟨i, hi⟩ : ∃ i, s i ≠ t i := by
        by_contra h; push Not at h; exact hst (funext h)
      apply measure_mono_null _ (coord_null i)
      intro x ⟨h1, h2⟩
      simp only [Set.mem_preimage, Pos, Set.mem_ofPred_eq, sgnM_apply] at h1 h2 ⊢
      have a1 := h1 i; have a2 := h2 i
      cases hs : s i <;> cases ht : t i <;> simp_all <;> linarith)
    MeasurableSet.univ (fun _ => Set.subset_univ _)
  simp only [heq, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    at hsum
  norm_num at hsum
  exact hsum

/-! ## Permutations of the coordinates -/

/-- The chamber `x₀ ≥ x₁ ≥ x₂ ≥ x₃ ≥ 0`. -/
def Dch : Set E4 := {x | x 1 ≤ x 0 ∧ x 2 ≤ x 1 ∧ x 3 ≤ x 2 ∧ 0 ≤ x 3}

theorem Dch_meas : MeasurableSet Dch := by
  have : Dch = {x : E4 | x 1 ≤ x 0} ∩ ({x : E4 | x 2 ≤ x 1} ∩
      ({x : E4 | x 3 ≤ x 2} ∩ {x : E4 | 0 ≤ x 3})) := by
    ext; simp [Dch]
  rw [this]
  exact (measurableSet_le (measurable_pi_apply 1) (measurable_pi_apply 0)).inter
    ((measurableSet_le (measurable_pi_apply 2) (measurable_pi_apply 1)).inter
      ((measurableSet_le (measurable_pi_apply 3) (measurable_pi_apply 2)).inter
        (measurableSet_le measurable_const (measurable_pi_apply 3))))

theorem perm_apply (σ : Equiv.Perm
    (Fin 4)) (x : E4) : Matrix.toLin' (σ.permMatrix ℝ) x = x ∘ σ := by
  rw [Matrix.toLin'_apply, Matrix.permMatrix_mulVec]

theorem perm_det (σ : Equiv.Perm (Fin 4)) : |(σ.permMatrix ℝ).det| = 1 := by
  rw [Matrix.det_permutation]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

theorem gd_perm (σ : Equiv.Perm (Fin 4)) (x : E4) : gd (Matrix.toLin' (σ.permMatrix ℝ)
    x) = gd x := by
  rw [perm_apply]; unfold gd; congr 2
  exact Equiv.sum_comp σ (fun i => x i ^ 2)

theorem Dch_anti {y : E4} (h : y ∈ Dch) : Antitone y := by
  obtain ⟨h1, h2, h3, _⟩ := h
  rw [Fin.antitone_iff_succ_le]
  intro i; fin_cases i <;> simpa

theorem sort_unique {x : E4} (hx : Function.Injective x) {σ σ' : Equiv.Perm (Fin 4)}
    (h : x ∘ σ ∈ Dch) (h' : x ∘ σ' ∈ Dch) : σ = σ' := by
  have s1 : StrictAnti (x ∘ σ) := (Dch_anti h).strictAnti_of_injective (hx.comp σ.injective)
  have s2 : StrictAnti (x ∘ σ') := (Dch_anti h').strictAnti_of_injective (hx.comp σ'.injective)
  have m1 : StrictMono (OrderDual.toDual ∘ x ∘ σ) := fun a b hab => s1 hab
  have m2 : StrictMono (OrderDual.toDual ∘ x ∘ σ') := fun a b hab => s2 hab
  have hr : Set.range (OrderDual.toDual ∘ x ∘ σ) = Set.range (OrderDual.toDual ∘ x ∘ σ') := by
    rw [Set.range_comp, Set.range_comp, Set.range_comp, Set.range_comp, σ.range_eq_univ,
        σ'.range_eq_univ]
  have := (StrictMono.range_inj_of_wellFoundedLT m1 m2).mp hr
  ext i
  have hi := congrFun this i
  simp only [Function.comp_apply, OrderDual.toDual_inj] at hi
  exact congrArg _ (hx hi)

theorem chamber_mass_bound : 24 * gν Dch ≤ gν Pos := by
  have hA : ∀ σ : Equiv.Perm (Fin 4), MeasurableSet ((Matrix.toLin' (σ.permMatrix ℝ)) ⁻¹'
      Dch) := fun σ =>
    (mp_of_det (perm_det σ)).measurable Dch_meas
  have heq : ∀ σ : Equiv.Perm (Fin 4), gν ((Matrix.toLin' (σ.permMatrix ℝ)) ⁻¹'
      Dch) = gν Dch := fun σ =>
    gν_preimage (mp_of_det (perm_det σ)) (gd_perm σ) Dch_meas
  have hsum := sum_gν_le (Finset.univ : Finset (Equiv.Perm (Fin 4)))
    (fun σ => (Matrix.toLin' (σ.permMatrix ℝ)) ⁻¹' Dch) hA
    (fun σ _ σ' _ hne => by
      have hsub : (Matrix.toLin' (σ.permMatrix ℝ)) ⁻¹' Dch ∩ (Matrix.toLin'
          (σ'.permMatrix ℝ)) ⁻¹' Dch ⊆
          ⋃ p : {p : Fin 4 × Fin 4 // p.1 ≠ p.2}, {x : E4 | x p.1.1 = x p.1.2} := by
        intro x ⟨h1, h2⟩
        simp only [Set.mem_preimage, perm_apply] at h1 h2
        by_contra hno
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hno
        have hinj : Function.Injective x := by
          intro a b hab; by_contra hne'; exact hno ⟨(a, b), hne'⟩ hab
        exact hne (sort_unique hinj h1 h2)
      apply measure_mono_null hsub
      exact measure_iUnion_null (fun p => diff_null p.2))
    Pos_meas
    (fun σ x hx => by
      simp only [Set.mem_preimage, perm_apply] at hx
      intro j
      have hd := hx
      obtain ⟨h1, h2, h3, h4⟩ := hd
      have key : ∀ k : Fin 4, 0 ≤ (x ∘ σ) k := by
        intro k
        fin_cases k <;> simp only [Function.comp_apply] at h1 h2 h3 h4 ⊢ <;> simp <;> linarith
      have := key (σ.symm j)
      simpa using this)
  simp only [heq, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at hsum
  norm_num at hsum
  exact hsum

/-! ## Three images of the cone in the chamber -/

/-- The cone `K = {x₁ ≥ x₂ ≥ x₃ ≥ 0, x₀ ≥ x₁ + x₂ + x₃}`. -/
def Kc : Set E4 := {x | x 2 ≤ x 1 ∧ x 3 ≤ x 2 ∧ 0 ≤ x 3 ∧ x 1 + x 2 + x 3 ≤ x 0}

theorem Kc_meas : MeasurableSet Kc := by
  have : Kc = {x : E4 | x 2 ≤ x 1} ∩ ({x : E4 | x 3 ≤ x 2} ∩ ({x : E4 | 0 ≤ x 3} ∩
      {x : E4 | x 1 + x 2 + x 3 ≤ x 0})) := by
    ext; simp [Kc]
  rw [this]
  exact (measurableSet_le (measurable_pi_apply 2) (measurable_pi_apply 1)).inter
    ((measurableSet_le (measurable_pi_apply 3) (measurable_pi_apply 2)).inter
      ((measurableSet_le measurable_const (measurable_pi_apply 3)).inter
        (measurableSet_le
            (((measurable_pi_apply 1).add (measurable_pi_apply 2)).add (measurable_pi_apply 3))
          (measurable_pi_apply 0))))

/-- The reflection in `α = (1,−1,−1,−1)/2`. -/
noncomputable def Ra : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1/2, 1/2, 1/2, 1/2; 1/2, 1/2, -1/2, -1/2; 1/2, -1/2, 1/2, -1/2; 1/2, -1/2, -1/2, 1/2]
/-- The reflection in `β = (1,−1,−1,1)/2`. -/
noncomputable def Rb : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1/2, 1/2, 1/2, -1/2; 1/2, 1/2, -1/2, 1/2; 1/2, -1/2, 1/2, 1/2; -1/2, 1/2, 1/2, 1/2]

theorem mulVec4 (M : Matrix (Fin 4) (Fin 4) ℝ) (x : E4) (i : Fin 4) :
    Matrix.mulVec M x i = M i 0 * x 0 + M i 1 * x 1 + M i 2 * x 2 + M i 3 * x 3 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem Ra_sq : Ra * Ra = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_four, Ra,
      Matrix.one_apply]
theorem Rb_sq : Rb * Rb = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_four, Rb,
      Matrix.one_apply]

theorem abs_det_of_sq {M : Matrix (Fin 4) (Fin 4) ℝ} (h : M * M = 1) : |M.det| = 1 := by
  have : M.det * M.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
  rcases mul_self_eq_one_iff.mp this with h1 | h1 <;> simp [h1]

theorem norm4 (x : E4) : ∑ i, x i ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  simp [Fin.sum_univ_four]

theorem gd_Ra (x : E4) : gd (Matrix.toLin' Ra x) = gd x := by
  unfold gd; congr 2; rw [norm4, norm4, Matrix.toLin'_apply]
  simp only [mulVec4]; simp [Ra]; ring
theorem gd_Rb (x : E4) : gd (Matrix.toLin' Rb x) = gd x := by
  unfold gd; congr 2; rw [norm4, norm4, Matrix.toLin'_apply]
  simp only [mulVec4]; simp [Rb]; ring

/-- The matrices `1`, `r_α`, `r_α r_β`; the preimages of `K` under them lie in the chamber. -/
noncomputable def Hk : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ := ![1, Ra, Ra * Rb]

theorem Hk_det (k : Fin 3) : |(Hk k).det| = 1 := by
  fin_cases k
  · simp [Hk]
  · exact abs_det_of_sq Ra_sq
  · show |(Ra * Rb).det| = 1
    rw [Matrix.det_mul, abs_mul, abs_det_of_sq Ra_sq, abs_det_of_sq Rb_sq, one_mul]

theorem gd_Hk (k : Fin 3) (x : E4) : gd (Matrix.toLin' (Hk k) x) = gd x := by
  fin_cases k
  · simp [Hk]
  · exact gd_Ra x
  · show gd (Matrix.toLin' (Ra * Rb) x) = gd x
    have h1 := gd_Ra (Matrix.mulVec Rb x)
    have h2 := gd_Rb x
    rw [Matrix.toLin'_apply] at h1 h2 ⊢
    rw [← Matrix.mulVec_mulVec, h1, h2]

/-- The conditions for `Hk k y ∈ K`, in the coordinates of `y`. -/
theorem Hk_mem (k : Fin 3) (y : E4) : Matrix.toLin' (Hk k) y ∈ Kc ↔
    (k = 0 → y 2 ≤ y 1 ∧ y 3 ≤ y 2 ∧ 0 ≤ y 3 ∧ y 1 + y 2 + y 3 ≤ y 0) ∧
    (k = 1 → y 2 ≤ y 1 ∧ y 3 ≤ y 2 ∧ 0 ≤ y 0 + y 3 - y 1 - y 2 ∧ y 0 ≤ y 1 + y 2 + y 3) ∧
    (k = 2 → y 2 ≤ y 1 ∧ y 1 ≤ y 0 ∧ y 0 + y 3 ≤ y 1 + y 2 ∧ 0 ≤ y 3) := by
  fin_cases k
  · simp only [Hk, Kc, Set.mem_ofPred_eq, Matrix.toLin'_apply]
    simp
  · simp only [Hk, Kc, Set.mem_ofPred_eq, Matrix.toLin'_apply, mulVec4]
    simp [Ra]
    constructor
    · rintro ⟨a, b, c, d⟩; refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨a, b, c, d⟩; refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · simp only [Hk, Kc, Set.mem_ofPred_eq, Matrix.toLin'_apply, mulVec4]
    simp [Ra, Rb, Matrix.vecHead, Matrix.vecTail]
    constructor
    · rintro ⟨a, b, c, d⟩; refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨a, b, c, d⟩; refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem cone_mass_bound : 3 * gν Kc ≤ gν Dch := by
  have hA : ∀ k, MeasurableSet ((Matrix.toLin' (Hk k)) ⁻¹' Kc) := fun k =>
    (mp_of_det (Hk_det k)).measurable Kc_meas
  have heq : ∀ k, gν ((Matrix.toLin' (Hk k)) ⁻¹' Kc) = gν Kc := fun k =>
    gν_preimage (mp_of_det (Hk_det k)) (gd_Hk k) Kc_meas
  have hnull : volume ({y : E4 | ∑ i, ![1, -1, -1, -1] i * y i = 0} ∪
      {y : E4 | ∑ i, ![1, -1, -1, 1] i * y i = 0}) = 0 :=
    measure_union_null (hyper_null _ (by intro h; have := congrFun h 0; simp at this))
      (hyper_null _ (by intro h; have := congrFun h 0; simp at this))
  have hsum := sum_gν_le (Finset.univ : Finset (Fin 3)) (fun k => (Matrix.toLin' (Hk k)) ⁻¹' Kc) hA
    (fun k _ l _ hkl => by
      apply measure_mono_null _ hnull
      intro y ⟨h1, h2⟩
      simp only [Set.mem_preimage, Hk_mem] at h1 h2
      simp only [Set.mem_union, Set.mem_ofPred_eq, Fin.sum_univ_four]
      simp
      fin_cases k <;> fin_cases l <;> simp at hkl h1 h2 <;>
        first
        | (left; linarith [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2])
        | (right; linarith [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2]))
    Dch_meas
    (fun k y hy => by
      simp only [Set.mem_preimage, Hk_mem] at hy
      simp only [Dch, Set.mem_ofPred_eq]
      fin_cases k <;> simp at hy <;> obtain ⟨a, b, c, d⟩ := hy <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
  simp only [heq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  norm_num at hsum
  exact hsum

/-- `1152 ν(K) ≤ π² = ν(ℝ⁴)`: the Gaussian measure of the cone `K` is at most `1/1152` of the
total. -/
theorem cone_bound : 1152 * gν Kc ≤ ENNReal.ofReal (π ^ 2) := by
  rw [← gν_univ]
  calc 1152 * gν Kc = 16 * (24 * (3 * gν Kc)) := by rw [← mul_assoc, ← mul_assoc]; norm_num
    _ ≤ 16 * (24 * gν Dch) := by gcongr; exact cone_mass_bound
    _ ≤ 16 * gν Pos := by gcongr; exact chamber_mass_bound
    _ ≤ gν Set.univ := positive_mass_bound

end D4Packing.Scalar
