/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Reduction.Defs

/-!
# Tools for Section 3: bilinear forms, configurations and the radial form

Algebra of the bilinear form `bil Q u v = uᵗQv`; Lemma 3.2 and Lemma 4.1 (a) and (b) for families
over any finite index type (`cap_gen`, `posA_gen`, `posB_gen`); configurations from finite sets of
points; and `radial_form`, the nonnegative two-point form
`0 ≤ cμ² + 2μ bᵗ Σ_i v(a_i) + Σ_{i,j} 𝒦(a_i, a_j, x_ij)` that starts the proofs of Lemma 3.4 and
Proposition 3.8.
-/

namespace D4Packing.Reduction

open Real Finset D4Packing.PackingBounds

/-! ## The bilinear form -/

section bil
variable {α β : Type*} [Fintype α] [Fintype β]

theorem bil_nonneg {Q : Matrix α α ℝ} (hQ : Q.PosSemidef) (u : α → ℝ) : 0 ≤ bil Q u u := by
  have h := hQ.dotProduct_mulVec_nonneg u
  simpa [bil, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using h

theorem bil_add_left (Q : Matrix α β ℝ) (u u' : α → ℝ) (v : β → ℝ) :
    bil Q (u + u') v = bil Q u v + bil Q u' v := by
  simp [bil, add_mul, Finset.sum_add_distrib]

theorem bil_add_right (Q : Matrix α β ℝ) (u : α → ℝ) (v v' : β → ℝ) :
    bil Q u (v + v') = bil Q u v + bil Q u v' := by
  simp [bil, mul_add, Finset.sum_add_distrib]

theorem bil_zero_left (Q : Matrix α β ℝ) (v : β → ℝ) : bil Q 0 v = 0 := by simp [bil]

theorem bil_zero_right (Q : Matrix α β ℝ) (u : α → ℝ) : bil Q u 0 = 0 := by simp [bil]

theorem bil_smul_left (Q : Matrix α β ℝ) (c : ℝ) (u : α → ℝ) (v : β → ℝ) :
    bil Q (c • u) v = c * bil Q u v := by
  simp [bil, Finset.mul_sum, mul_assoc]

theorem bil_smul_right (Q : Matrix α β ℝ) (c : ℝ) (u : α → ℝ) (v : β → ℝ) :
    bil Q u (c • v) = c * bil Q u v := by
  simp only [bil, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem bil_sum_left {κ : Type*} (Q : Matrix α β ℝ) (s : Finset κ) (u : κ → α → ℝ) (v : β → ℝ) :
    bil Q (∑ i ∈ s, u i) v = ∑ i ∈ s, bil Q (u i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bil_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, bil_add_left, ih]

theorem bil_sum_right {κ : Type*} (Q : Matrix α β ℝ) (s : Finset κ) (u : α → ℝ) (v : κ → β → ℝ) :
    bil Q u (∑ i ∈ s, v i) = ∑ i ∈ s, bil Q u (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bil_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, bil_add_right, ih]

theorem bil_transpose (Q : Matrix α β ℝ) (u : α → ℝ) (v : β → ℝ) :
    bil Q.transpose v u = bil Q u v := by
  simp only [bil, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem bil_fromBlocks {γ δ : Type*} [Fintype γ] [Fintype δ] (A : Matrix α β ℝ) (B : Matrix α δ ℝ)
    (C : Matrix γ β ℝ) (E : Matrix γ δ ℝ) (u : α → ℝ) (x : γ → ℝ) (v : β → ℝ) (y : δ → ℝ) :
    bil (Matrix.fromBlocks A B C E) (Sum.elim u x) (Sum.elim v y)
      = bil A u v + bil B u y + bil C x v + bil E x y := by
  simp only [bil, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_add_distrib]
  ring

end bil

/-! ## Conditionals -/

theorem ifneg {c : Prop} [Decidable c] {α : Sort*} {a b : α} (h : ¬c) :
    (if c then a else b) = b := by
  simp [h]

theorem ifpos {c : Prop} [Decidable c] {α : Sort*} {a b : α} (h : c) :
    (if c then a else b) = a := by
  simp [h]

/-! ## Sums over two and three indices -/

theorem sum2_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (F : ι → ι → ℝ) :
    ∑ i, ∑ j, F i j = ∑ m, ∑ m', F (e.symm m) (e.symm m') := by
  refine Fintype.sum_equiv e _ _ fun i => ?_
  refine Fintype.sum_equiv e _ _ fun j => ?_
  simp

/-- Lemma 4.1 (a), first claim, for points indexed by any finite type. -/
theorem posA_gen (hpos : PosAHyp) {ℓ : ℕ} (Q : Matrix (Fin ℓ) (Fin ℓ) ℝ) (hQ : Q.PosSemidef) (k : ℕ)
    (hk : 1 ≤ k) {ι : Type} [Fintype ι] (x : ι → E4) (p : ι → Fin ℓ → ℝ) (hx : ∀ i, ‖x i‖ = 1) :
    0 ≤ ∑ i, ∑ j, bil Q (p i) (p j) * Zk k (inner ℝ (x i) (x j)) := by
  classical
  have h := hpos ℓ Q hQ k hk _ (fun m => x ((Fintype.equivFin ι).symm m))
    (fun m => p ((Fintype.equivFin ι).symm m)) (fun m => hx _)
  rw [sum2_equiv (Fintype.equivFin ι)]
  exact h

/-- Lemma 4.1 (b) for `k ≥ 1`, for points indexed by any finite type. -/
theorem posB_gen (hpos : PosBHyp) {ℓ : ℕ} (F : Matrix (Fin ℓ) (Fin ℓ) ℝ) (hF : F.PosSemidef) (k : ℕ)
    (hk : 1 ≤ k) {ι : Type} [Fintype ι] (r : E4) (x : ι → E4) (q : ι → Fin ℓ → ℝ) (hr : ‖r‖ = 1)
    (hx : ∀ i, ‖x i‖ = 1) :
    0 ≤ ∑ j, ∑ l, bil F (q j) (q l) * Hk k (inner ℝ r (x j)) (inner ℝ r (x l)) (inner ℝ
        (x j) (x l)) := by
  classical
  have h := hpos ℓ F hF k hk _ r (fun m => x ((Fintype.equivFin ι).symm m))
    (fun m => q ((Fintype.equivFin ι).symm m)) hr (fun m => hx _)
  rw [sum2_equiv (Fintype.equivFin ι)]
  exact h

/-- Lemma 3.2 for unit vectors indexed by any finite type, all with `⟨e, y_k⟩ ≥ 0`. -/
theorem cap_gen (hcap : CapHyp) {κ : Type} [Fintype κ] (y : κ → E4) (e : E4) (hy : ∀ k, ‖y k‖ = 1)
    (he : ‖e‖ = 1) (hyy : ∀ k l, k ≠ l → inner ℝ (y k) (y l) ≤ 1 / 2)
    (hpos : ∀ k, 0 ≤ inner ℝ e (y k)) :
    ∑ k, max (gM (inner ℝ e (y k))) 0 ≤ 6.1 := by
  classical
  have h := hcap _ (fun m => y ((Fintype.equivFin κ).symm m)) e (fun m => hy _) he
    (fun i j hij => hyy _ _ (fun hh => hij ((Fintype.equivFin κ).symm.injective hh)))
  rw [Finset.filter_true_of_mem (fun i _ => hpos _)] at h
  have e1 : ∑ k, max (gM (inner ℝ e (y k))) 0
      = ∑ m, max (gM (inner ℝ e (y ((Fintype.equivFin κ).symm m)))) 0 := by
    refine Fintype.sum_equiv (Fintype.equivFin κ) _ _ fun i => ?_
    simp
  rw [e1]
  exact h

/-! ## Configurations from finite sets -/

/-- A finite set of points with norms in `[1, R]` and mutual distances at least `1` is a
configuration, with `h = |z|` and `x = z/|z|`. -/
theorem Config.of_finset (Z : Finset E4) (R : ℝ) (hZ : ∀ z ∈ Z, 1 ≤ ‖z‖ ∧ ‖z‖ ≤ R)
    (hsep : SepSet 1 Z) :
    Config (ι := Z) R (fun i => ‖(i : E4)‖) (fun i => (‖(i : E4)‖)⁻¹ • (i : E4)) := by
  refine ⟨fun i => ?_, fun i => (hZ i i.2).1, fun i => (hZ i i.2).2, fun i j hij => ?_⟩
  · have h1 := (hZ i i.2).1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by positivity)]
  · have hi := (hZ i i.2).1
    have hj := (hZ j j.2).1
    have hd := hsep i i.2 j j.2 (fun hh => hij (Subtype.ext hh))
    rw [dist_eq_norm] at hd
    have hsq : (1 : ℝ) ≤ ‖(i : E4) - (j : E4)‖ ^ 2 := by nlinarith
    rw [norm_sub_sq_real] at hsq
    have hin : 2 * ‖(i : E4)‖ * ‖(j : E4)‖ * inner ℝ ((‖(i : E4)‖)⁻¹ • (i : E4)) ((‖(j : E4)‖)⁻¹
            • (j : E4))
        = 2 * inner ℝ (i : E4) (j : E4) := by
      rw [real_inner_smul_left, real_inner_smul_right]
      field_simp
    rw [hin]
    linarith

theorem Config.pos {ι : Type} {R : ℝ} {h : ι → ℝ} {x : ι → E4} (cfg : Config R h x) (i : ι) :
    0 < h i :=
  lt_of_lt_of_le one_pos (cfg.lo i)

theorem Config.mono {ι : Type} {R R' : ℝ} {h : ι → ℝ} {x : ι → E4} (cfg : Config R h x)
    (hR : R ≤ R') :
    Config R' h x :=
  ⟨cfg.unit, cfg.lo, fun i => (cfg.hi i).trans hR, cfg.sep⟩

/-! ## The radial form -/

theorem Zk_zero (t : ℝ) : Zk 0 t = 1 := by simp [Zk, Uk]

theorem sum_bv (X : RadialData) {ι : Type} [Fintype ι] (a : ι → ℝ) :
    ∑ i, X.bv (a i) = ∑ k, X.b k * (∑ i, vvec X.ℓ (a i)) k := by
  simp only [RadialData.bv, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- The two-point form of the proofs of Lemma 3.4 and Proposition 3.8: for unit vectors `x_i`,
numbers `h_i > 0`, `a_i = h_i² − 1` and any real `μ`,
`0 ≤ cμ² + 2μ bᵗ Σ_i v(a_i) + Σ_{i,j} 𝒦(a_i, a_j, x_ij)`, by Lemma 4.1 (a) applied to `M₀` with
`e = μ e₁` and `p_i = (0, v(a_i))`, and to `A_n`, `n ≥ 1`, with `p_i = h_iⁿ v(a_i)`. -/
theorem radial_form (hpos : PosAHyp) (X : RadialData) (hX : X.PSD) {ι : Type} [Fintype ι]
    (h : ι → ℝ) (x : ι → E4) (hx : ∀ i, ‖x i‖ = 1) (hh : ∀ i, 0 < h i) (μ : ℝ) :
    0 ≤ X.c * μ ^ 2 + 2 * μ * ∑ i, X.bv (h i ^ 2 - 1)
      + ∑ i, ∑ j, X.K (h i ^ 2 - 1) (h j ^ 2 - 1) (inner ℝ (x i) (x j)) := by
  classical
  set v : ι → Fin X.ℓ → ℝ := fun i => vvec X.ℓ (h i ^ 2 - 1) with hv
  have hs : ∀ i j, √((1 + (h i ^ 2 - 1)) * (1 + (h j ^ 2 - 1))) = h i * h j := by
    intro i j
    have e1 : (1 + (h i ^ 2 - 1)) * (1 + (h j ^ 2 - 1)) = (h i * h j) ^ 2 := by ring
    rw [e1, Real.sqrt_sq (mul_nonneg (hh i).le (hh j).le)]
  -- the kernel sum, degree by degree
  have hK : ∑ i, ∑ j, X.K (h i ^ 2 - 1) (h j ^ 2 - 1) (inner ℝ (x i) (x j))
      = ∑ n ∈ range (X.p + 1), ∑ i, ∑ j,
          bil (X.A n) (h i ^ n • v i) (h j ^ n • v j) * Zk n (inner ℝ (x i) (x j)) := by
    have e1 : ∀ i j, X.K (h i ^ 2 - 1) (h j ^ 2 - 1) (inner ℝ (x i) (x j))
        = ∑ n ∈ range (X.p + 1),
            bil (X.A n) (h i ^ n • v i) (h j ^ n • v j) * Zk n (inner ℝ (x i) (x j)) := by
      intro i j
      simp only [RadialData.K, Kker, hs]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [bil_smul_left, bil_smul_right, mul_pow]
      ring
    simp only [e1]
    calc ∑ i, ∑ j, ∑ n ∈ range (X.p + 1),
            bil (X.A n) (h i ^ n • v i) (h j ^ n • v j) * Zk n (inner ℝ (x i) (x j))
        = ∑ i, ∑ n ∈ range (X.p + 1), ∑ j,
            bil (X.A n) (h i ^ n • v i) (h j ^ n • v j) * Zk n (inner ℝ (x i) (x j)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  -- degree 0 with the first row and column of M₀
  have h0 : ∑ i, ∑ j, bil (X.A 0) (h i ^ 0 • v i) (h j ^ 0 • v j) * Zk 0 (inner ℝ (x i) (x j))
      = bil (X.A 0) (∑ i, v i) (∑ i, v i) := by
    simp only [pow_zero, one_smul, Zk_zero, mul_one]
    rw [bil_sum_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [bil_sum_right]
  have hM := bil_nonneg hX.1 (Sum.elim (fun _ : Unit => μ) (∑ i, v i))
  rw [M0, bil_fromBlocks] at hM
  have hb1 : bil (Matrix.of fun (_ : Unit) (j : Fin X.ℓ) => X.b j) (fun _ : Unit => μ) (∑ i, v i)
      = μ * ∑ i, X.bv (h i ^ 2 - 1) := by
    rw [sum_bv]
    simp only [bil, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hb2 : bil (Matrix.of fun (i : Fin X.ℓ) (_ : Unit) => X.b i) (∑ i, v i) (fun _ : Unit => μ)
      = μ * ∑ i, X.bv (h i ^ 2 - 1) := by
    rw [sum_bv]
    simp only [bil, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hc : bil (Matrix.of fun (_ _ : Unit) => X.c) (fun _ : Unit => μ) (fun _ : Unit => μ)
      = X.c * μ ^ 2 := by
    simp only [bil, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton]
    ring
  rw [hb1, hb2, hc] at hM
  -- degrees n ≥ 1
  have hn : ∀ n ∈ range X.p, 0 ≤ ∑ i, ∑ j,
      bil (X.A (n + 1)) (h i ^ (n + 1) • v i) (h j ^ (n + 1) • v j)
        * Zk (n + 1) (inner ℝ (x i) (x j)) := by
    intro n hn
    exact posA_gen hpos _ (hX.2 (n + 1) (by omega)
        (by have := Finset.mem_range.mp hn; omega)) (n + 1)
      (by omega) x _ hx
  rw [hK, Finset.sum_range_succ', h0]
  have := Finset.sum_nonneg hn
  linarith

end D4Packing.Reduction
