/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Capture.MidRangeGeometry
import D4Packing.Capture.LowRangeConfig
import D4Packing.Capture.RowConclusions

/-!
# The class B certificates: their check and their soundness

The class B certificates of the proof of Proposition 5.3: the certificates of the range
`49/100 ≤ t_σ(W) ≤ 3/4` of Section D.6, which this folder calls class B. After a best rotation,
the coordinates of a configuration are `n_i = ⟨e_i, u_i⟩` and `τ_{i,a} = ⟨e_i, f_{i,a}⟩` in
the class B frames, so `e_i = n_i u_i + Σ_a τ_{i,a} f_{i,a}`; unit vectors give the variety `V`:
`n_i² + 2n_i + |τ_i|² = 0`, on which `t = −2 Σ n_i`; and there are six stationarity equations. A
certificate gives `ν − 𝓠 = mᵗRm` on `V` (here `𝓠` is `PhiB`), with `𝓠` nonnegative on the interval,
and the weighted row-sum bound gives `|mᵗRm| ≤ β₀ + β₁M + β₂M²` with `M = Σ_i (n_i² + |τ_i|²) = t`,
since the squares of the monomials of degree `j` add up to at most `M^j`; so the interval `[T₀, T₁]`
is excluded when `ν + β₀ + β₁T₁ + β₂T₁² < 0`.

`CheckB` states this: the parts of `𝓠` are nonnegative, every stationary point of `V` has
`ν − 𝓠 ≥ −(β₀ + β₁M + β₂M²)`, and the final inequality holds.
-/

open scoped RealInnerProductSpace
open Finset

namespace D4Packing.Capture.Files

/-- A point of the class B coordinates, all `24 + 72` of them; the stationarity equations are kept
as constraints. -/
structure XB where
  /-- The normal coordinates `n_i`. -/
  n : Fin 24 → ℝ
  /-- The tangential coordinates `τ_{i,a}`. -/
  τ : Fin 24 → Fin 3 → ℝ

/-- The displacement `e_i = n_i u_i + Σ_a τ_{i,a} f_{i,a}`. -/
noncomputable def eB (x : XB) (i : Fin 24) : E4 := x.n i • U i + ∑ a, x.τ i a • FB i a

/-- The squared error `t = −2 Σ n_i` on `V`. -/
def tB (x : XB) : ℝ := -2 * ∑ i, x.n i

/-- The variety `V` of unit vectors: `n_i² + 2n_i + |τ_i|² = 0`. -/
def OnV (x : XB) : Prop := ∀ i, x.n i ^ 2 + 2 * x.n i + ∑ a, x.τ i a ^ 2 = 0

/-- The six stationarity equations of a best rotation. -/
def StatB (x : XB) : Prop := ∀ k l : Fin 4, k < l → ∑ i, ∑ a, x.τ i a * ⟪FB i a, Om k l (U i)⟫ = 0

/-- `M = Σ_i (n_i² + |τ_i|²)`, which is `t` on `V`. -/
def MB (x : XB) : ℝ := ∑ i, (x.n i ^ 2 + ∑ a, x.τ i a ^ 2)

/-- Adjacency of two roots: inner product `1/2`. -/
def Adj (i j : Fin 24) : Prop := ∑ k, ckI i k * ckI j k = 2

/-- Adjacency of two roots is decidable. -/
instance (i j : Fin 24) : Decidable (Adj i j) := by unfold Adj; infer_instance

/-- The form `c_ij = 318/625 − ⟨w_i, w_j⟩`. -/
noncomputable def capB (x : XB) (i j : Fin 24) : ℝ := CAP - ⟪U i + eB x i, U j + eB x j⟫

/-- The names of the forms of a class B certificate. -/
inductive BForm
  /-- `t − T₀`. -/
  | a
  /-- `T₁ − t`. -/
  | b
  /-- The mean `c̄` of the 96 forms `c_ij` on adjacent roots. -/
  | cbar
  /-- `c_ij`, for adjacent roots `i`, `j`. -/
  | cap (i j : Fin 24)

/-- The values of the forms: `a = t − T₀`, `b = T₁ − t`, `c̄ = (1/96) Σ_{edges} c`, `c_ij`. -/
noncomputable def bval (T0 T1 : ℝ) (x : XB) : BForm → ℝ
  | .a => tB x - T0
  | .b => T1 - tB x
  | .cbar => (1 / 96) * ∑ i, ∑ j, if i < j ∧ Adj i j then capB x i j else 0
  | .cap i j => capB x i j

/-- The side condition under which a form is nonnegative: adjacency for `c_ij`. -/
def BOK : BForm → Prop
  | .cap i j => Adj i j
  | _ => True

/-- The data of a class B certificate. -/
structure BData where
  /-- The sum of squares `mᵗFFᵗm`. -/
  S : XB → ℝ
  /-- The terms of a form times a sum of squares of linear forms. -/
  grams : List (BForm × (XB → ℝ))
  /-- The weight terms `w · c_ij · c_kl`. -/
  wts : List (Fin 24 × Fin 24 × Fin 24 × Fin 24 × ℝ)
  /-- The products `z · f · g` of two forms. -/
  prods : List (BForm × BForm × ℝ)
  /-- The constant `ν`. -/
  nu : ℝ
  /-- The bound `β₀` of the weighted row sums in degree `0`. -/
  β0 : ℝ
  /-- The bound `β₁` of the weighted row sums in degree `1`. -/
  β1 : ℝ
  /-- The bound `β₂` of the weighted row sums in degree `2`. -/
  β2 : ℝ

/-- The sum `𝓠` of the certificate. -/
noncomputable def PhiB (T0 T1 : ℝ) (D : BData) (x : XB) : ℝ :=
  D.S x + (D.grams.map fun g => bval T0 T1 x g.1 * g.2 x).sum +
  (D.wts.map fun w => w.2.2.2.2 * (capB x w.1 w.2.1 * capB x w.2.2.1 w.2.2.2.1)).sum +
  (D.prods.map fun p => p.2.2 * (bval T0 T1 x p.1 * bval T0 T1 x p.2.1)).sum

/-- The check of a class B certificate on `[T₀, T₁]`. -/
structure CheckB (T0 T1 : ℝ) (D : BData) : Prop where
  /-- The sum of squares is nonnegative. -/
  S_nn : ∀ x, 0 ≤ D.S x
  /-- The sums of squares in the Gram terms are nonnegative. -/
  grams_nn : ∀ g ∈ D.grams, ∀ x, 0 ≤ g.2 x
  /-- The forms in the Gram terms satisfy their side conditions. -/
  grams_ok : ∀ g ∈ D.grams, BOK g.1
  /-- The weights are nonnegative. -/
  wts_nn : ∀ w ∈ D.wts, 0 ≤ w.2.2.2.2
  /-- The weight terms are on adjacent roots. -/
  wts_ok : ∀ w ∈ D.wts, Adj w.1 w.2.1 ∧ Adj w.2.2.1 w.2.2.2.1
  /-- The multipliers of the products are nonnegative. -/
  prods_nn : ∀ p ∈ D.prods, 0 ≤ p.2.2
  /-- The forms in the products satisfy their side conditions. -/
  prods_ok : ∀ p ∈ D.prods, BOK p.1 ∧ BOK p.2.1
  /-- `β₁ ≥ 0`. -/
  β1_nn : 0 ≤ D.β1
  /-- `β₂ ≥ 0`. -/
  β2_nn : 0 ≤ D.β2
  /-- The identity with the weighted row-sum bound: `ν − 𝓠 ≥ −(β₀ + β₁M + β₂M²)` at every stationary
  point of `V`. -/
  main : ∀ x, OnV x → StatB x → -(D.β0 + D.β1 * MB x + D.β2 * MB x ^ 2) ≤ D.nu - PhiB T0 T1 D x
  /-- The final inequality `ν + β₀ + β₁T₁ + β₂T₁² < 0`. -/
  empty : D.nu + D.β0 + D.β1 * T1 + D.β2 * T1 ^ 2 < 0

/-! ### Soundness -/

section
variable {e : Fin 24 → E4}

/-- The class B coordinates of a configuration. -/
noncomputable def xOf (e : Fin 24 → E4) : XB where
  n i := ⟪e i, U i⟫
  τ i a := ⟪e i, FB i a⟫

lemma eB_xOf (i : Fin 24) : eB (xOf e) i = e i := (completeB i (e i)).symm

lemma norm_sq_xOf (i : Fin 24) : ‖e i‖ ^ 2 = (xOf e).n i ^ 2 + ∑ a, (xOf e).τ i a ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  have hc := completeB i (e i)
  calc ⟪e i, e i⟫ = ⟪e i, ⟪e i, U i⟫ • U i + ∑ a, ⟪e i, FB i a⟫ • FB i a⟫ :=
      congrArg (fun v => ⟪e i, v⟫) hc
    _ = _ := by
      rw [inner_add_right, inner_smul_right, inner_sum]
      simp only [inner_smul_right, xOf, sq]

lemma onV_xOf (h : Config e) : OnV (xOf e) := by
  intro i
  have h1 := inner_e_U h i
  have h2 := norm_sq_xOf (e := e) i
  simp only [xOf] at h1 h2 ⊢
  linarith

lemma tB_xOf (h : Config e) : tB (xOf e) = T (yOf e) := by
  unfold tB T
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  simp only [xOf, yOf]; rw [inner_e_U h]; ring

lemma MB_xOf : MB (xOf e) = T (yOf e) := by
  unfold MB T
  apply Finset.sum_congr rfl; intro i _
  rw [← norm_sq_xOf]; rfl

lemma statB_xOf (h : Config e) : StatB (xOf e) := by
  intro k l hkl
  have hne : k ≠ l := ne_of_lt hkl
  have h1 : ∀ i, ∑ a, (xOf e).τ i a * ⟪FB i a, Om k l (U i)⟫ = ⟪e i, Om k l (U i)⟫ := by
    intro i
    conv_rhs => rw [completeB i (e i)]
    rw [inner_add_left, inner_smul_left, inner_Om_self k l hne, mul_zero, zero_add, sum_inner]
    apply Finset.sum_congr rfl; intro a _
    rw [inner_smul_left]; rfl
  rw [Finset.sum_congr rfl (fun i _ => h1 i)]
  exact h.stat k l hne

lemma capB_nn (h : Config e) (i j : Fin 24) (hij : Adj i j) : 0 ≤ capB (xOf e) i j := by
  unfold capB
  rw [eB_xOf, eB_xOf]
  have hadj : ⟪U i, U j⟫ = 1 / 2 := by rw [U_inner]; unfold Adj at hij; rw [hij]; norm_num
  have := h.cap i j hadj
  linarith

lemma bval_nn (T0 T1 : ℝ) (h : Config e) (h0 : T0 ≤ T (yOf e)) (h1 : T (yOf e) ≤ T1) (f : BForm)
    (hf : BOK f) : 0 ≤ bval T0 T1 (xOf e) f := by
  cases f with
  | a => simp only [bval]; rw [tB_xOf h]; linarith
  | b => simp only [bval]; rw [tB_xOf h]; linarith
  | cbar =>
    simp only [bval]
    apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg; intro i _; apply Finset.sum_nonneg; intro j _
    split_ifs with hij
    · exact capB_nn h i j hij.2
    · exact le_refl _
  | cap i j => exact capB_nn h i j hf

/-- The soundness of a class B certificate: under its check, no configuration has `t ∈ [T₀, T₁]`. -/
theorem rowB_empty (T0 T1 : ℝ) (D : BData) (C : CheckB T0 T1 D) (h : Config e)
    (h0 : T0 ≤ T (yOf e)) (h1 : T (yOf e) ≤ T1) : False := by
  have hPhi : 0 ≤ PhiB T0 T1 D (xOf e) := by
    unfold PhiB
    have l1 : 0 ≤ (D.grams.map fun g => bval T0 T1 (xOf e) g.1 * g.2 (xOf e)).sum := by
      apply List.sum_nonneg; intro t ht
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 ht
      exact mul_nonneg (bval_nn T0 T1 h h0 h1 _ (C.grams_ok g hg)) (C.grams_nn g hg _)
    have l2 : 0 ≤ (D.wts.map fun w => w.2.2.2.2 * (capB (xOf e) w.1 w.2.1 *
        capB (xOf e) w.2.2.1 w.2.2.2.1)).sum := by
      apply List.sum_nonneg; intro t ht
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 ht
      exact mul_nonneg (C.wts_nn w hw) (mul_nonneg (capB_nn h _ _ (C.wts_ok w hw).1)
        (capB_nn h _ _ (C.wts_ok w hw).2))
    have l3 : 0 ≤
        (D.prods.map fun p => p.2.2 * (bval T0 T1 (xOf e) p.1 * bval T0 T1 (xOf e) p.2.1)).sum := by
      apply List.sum_nonneg; intro t ht
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
      exact mul_nonneg (C.prods_nn p hp) (mul_nonneg (bval_nn T0 T1 h h0 h1 _ (C.prods_ok p hp).1)
        (bval_nn T0 T1 h h0 h1 _ (C.prods_ok p hp).2))
    have := C.S_nn (xOf e)
    linarith
  have hm := C.main (xOf e) (onV_xOf h) (statB_xOf h)
  rw [MB_xOf] at hm
  have hT0 : 0 ≤ T (yOf e) := T_nn
  have hb1 := C.β1_nn
  have hb2 := C.β2_nn
  have hE := C.empty
  have hsq : T (yOf e) ^ 2 ≤ T1 ^ 2 := pow_le_pow_left₀ hT0 h1 2
  nlinarith

end

/-- What a class B certificate concludes, from its check. -/
theorem capB_concl (T0 T1 : ℝ) (hc : ∃ D, CheckB T0 T1 D) : CapBRowConcl T0 T1 := by
  rintro W σ hW ⟨h0, h1⟩
  obtain ⟨D, C⟩ := hc
  obtain ⟨e, he, hT⟩ := config_of W σ hW
  rw [← hT] at h0 h1
  exact rowB_empty T0 T1 D C he h0 h1

end D4Packing.Capture.Files
