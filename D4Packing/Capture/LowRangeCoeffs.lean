/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Capture.LowRangeAlgebra

/-!
# The check of a class A identity as finite conditions on its rational coefficients

The check `CheckAC` of a class A identity of Proposition 5.3 (an identity of the range
`t_σ(W) ≤ 49/100` of Section D.6, which this folder calls class A) on its rational coefficients:
* the multipliers of the products of forms and of the Cauchy–Schwarz terms are nonnegative, and the
  forms used satisfy their side conditions (`NameOK`);
* every `Z̃` is `M·diag(d)·Mᵗ` with `d ≥ 0`;
* the stationarity equations are solved as `c = Bc′` in 66 free coordinates `c′` (`1 − BE = MS`, `S`
  the `6 × 72` stationarity matrix), and then `γ − t + ŝG − Q` at `y = (Bc′, α, X)` equals `zᵗAz`
  for `z = (1, c′, α, X_{i<j})` and a symmetric rational `A` such that `A − κLLᵗ` is weakly
  diagonally dominant for an integer matrix `L` and `κ = 4^{−P}`.

`checkA_of_coeff` derives `CheckA` from these and `ŝ ≥ 0`.
-/

open scoped RealInnerProductSpace
open Finset MvPolynomial Matrix

namespace D4Packing.Capture.Files

/-- The index set of the coordinates `X_ij`, `i < j`. -/
abbrev Pr := {p : Fin 24 × Fin 24 // p.1 < p.2}

/-- The variables of the reduced coordinate space: `c′` (66), `α` (24), `X_{i<j}` (276). -/
abbrev Var := Fin 66 ⊕ Fin 24 ⊕ Pr

/-- The entries `⟨f_{r,a}, Ω_kl u_r⟩` of the stationarity equations. -/
def omQ (k l : Fin 4) (r : Fin 24) (a : Fin 3) : ℚ :=
    ((frI r a k * ckI r l - frI r a l * ckI r k : ℤ) : ℚ) / 4

/-- The stationarity matrix `S`, with rows indexed by `(k, l)`, zero unless `k < l`. -/
def Smat : Matrix (Fin 4 × Fin 4) (Fin 24 × Fin 3) ℚ :=
    fun kl ra => if kl.1 < kl.2 then omQ kl.1 kl.2 ra.1 ra.2 else 0

/-- The point `y = (B c′, α, X)` with polynomial coordinates. -/
noncomputable def yPoly (B : Matrix (Fin 24 × Fin 3) (Fin 66) ℚ) : YG (MvPolynomial Var ℚ) where
  c j a := ∑ f, C (B (j, a) f) * X (Sum.inl f)
  al r := X (Sum.inr (Sum.inl r))
  X i j := if h : i < j then X (Sum.inr (Sum.inr ⟨(i, j), h⟩)) else 0

/-- The vector `z = (1, c′, α, X)` of polynomial coordinates. -/
noncomputable def zP : Option Var → MvPolynomial Var ℚ
  | none => 1
  | some v => X v

/-- The main condition of `CheckAC`: the stationarity equations are solved as `c = Bc′`, and
`γ − t + ŝG − Q` at `y = (Bc′, α, X)` is `zᵗAz` with `A − κLLᵗ` weakly diagonally dominant. -/
def TestE (P : RowPQ) (D : RowDataQ) : Prop :=
  ∃ (B : Matrix (Fin 24 × Fin 3) (Fin 66) ℚ) (E : Matrix (Fin 66) (Fin 24 × Fin 3) ℚ)
    (M : Matrix (Fin 24 × Fin 3) (Fin 4 × Fin 4) ℚ), 1 - B * E = M * Smat ∧
  ∃ A : Matrix (Option Var) (Option Var) ℚ, (∀ a b, A a b = A b a) ∧
    RG P D (yPoly B) = ∑ a, ∑ b, C (A a b) * zP a * zP b ∧
  ∃ (L : Matrix (Option Var) (Option Var) ℤ) (Pexp : ℤ),
    ∀ i,
      offAbs (A - (4 : ℚ) ^ (-Pexp) • (L.map (Int.cast : ℤ → ℚ) * (L.map (Int.cast : ℤ → ℚ))ᵀ)) i ≤
      (A - (4 : ℚ) ^ (-Pexp) • (L.map (Int.cast : ℤ → ℚ) * (L.map (Int.cast : ℤ → ℚ))ᵀ)) i i

/-- The check of a class A identity on its rational parameters `P` and coefficients `D`. -/
structure CheckAC (P : RowPQ) (D : RowDataQ) : Prop where
  /-- The multipliers of the products of forms are nonnegative. -/
  prods_nn : ∀ x ∈ D.prods, 0 ≤ x.2.2
  /-- The forms in the products satisfy their side conditions. -/
  prods_ok : ∀ x ∈ D.prods, NameOK P.toReal x.1 ∧ NameOK P.toReal x.2.1
  /-- Every `Z̃` is `M·diag(d)·Mᵗ` with `d ≥ 0`. -/
  zs_ldl : ∀ z ∈ D.zs, ∃ (M : Matrix (Fin 24) (Fin 24) ℚ) (d : Fin 24 → ℚ), (∀ k, 0 ≤ d k) ∧
    ∀ i j, z.2.2 i j = ∑ k, M i k * d k * M j k
  /-- The forms multiplying the `Z̃` satisfy their side conditions. -/
  zs_ok : ∀ z ∈ D.zs, NameOK P.toReal z.1
  /-- The weights of the Cauchy–Schwarz terms are nonnegative. -/
  cs_nn : ∀ w ∈ D.cs, 0 ≤ w.2.2
  /-- The identity, with the stationarity equations solved. -/
  testE : TestE P D

/-! ### Pieces -/

lemma inner_F_Om (k l : Fin 4) (hkl : k < l) (r : Fin 24) (a : Fin 3) :
    ⟪F r a, Om k l (U r)⟫ = (omQ k l r a : ℝ) := by
  rw [inner_eq]
  simp only [F, U, Om, PiLp.toLp_apply, omQ, Fin.sum_univ_four]
  push_cast
  fin_cases k <;> fin_cases l <;> simp at hkl ⊢ <;> ring

lemma stat_mulVec (y : Y) (hs : Stat y) :
    (Smat.map (Rat.cast : ℚ → ℝ)) *ᵥ (fun ra => y.c ra.1 ra.2) = 0 := by
  funext kl
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Smat, Pi.zero_apply]
  split_ifs with h
  · have := hs kl.1 kl.2 h
    rw [Fintype.sum_prod_type]
    simp only [← inner_F_Om kl.1 kl.2 h]
    exact this
  · simp

lemma elim_eq (B : Matrix (Fin 24 × Fin 3) (Fin 66) ℚ) (E : Matrix (Fin 66) (Fin 24 × Fin 3) ℚ)
    (M : Matrix (Fin 24 × Fin 3) (Fin 4 × Fin 4) ℚ) (hBE : 1 - B * E = M * Smat) (y : Y)
    (hs : Stat y) (ra) :
    y.c ra.1 ra.2 = ∑ f, (B ra f : ℝ) * ∑ kb, (E f kb : ℝ) * y.c kb.1 kb.2 := by
  set cv : Fin 24 × Fin 3 → ℝ := fun ra => y.c ra.1 ra.2 with hcv
  have hS : (Smat.map (Rat.castHom ℝ)) *ᵥ cv = 0 := stat_mulVec y hs
  have key : (B.map (Rat.castHom ℝ)) *ᵥ ((E.map (Rat.castHom ℝ)) *ᵥ cv) = cv := by
    have h1 : ((1 - B * E).map (Rat.castHom ℝ)) *ᵥ cv = ((M * Smat).map (Rat.castHom ℝ)) *ᵥ cv := by
      rw [hBE]
    rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, hS, Matrix.mulVec_zero,
      Matrix.map_sub _ (fun a b => map_sub _ a b),
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.sub_mulVec, Matrix.one_mulVec,
          Matrix.map_mul,
      ← Matrix.mulVec_mulVec, sub_eq_zero] at h1
    exact h1.symm
  rw [show y.c ra.1 ra.2 = cv ra from rfl, ← key]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Rat.coe_castHom]
  rfl

/-- `RG` depends on `X` only through `X_ij`, `i < j`. -/
lemma RG_congr {R : Type*} [CommRing R] [Algebra ℚ R] (P : RowPQ) (D : RowDataQ) (y y' : YG R)
    (hc : y.c = y'.c) (hal : y.al = y'.al) (hX : ∀ i j, i < j → y.X i j = y'.X i j) :
    RG P D y = RG P D y' := by
  have hXv : ∀ i j, XvG y i j = XvG y' i j := by
    intro i j; unfold XvG
    split_ifs with h1 h2
    · rw [hal]
    · exact hX i j h2
    · exact hX j i (lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h1))
  have hu : ∀ k j, utauG y k j = utauG y' k j := by intro k j; unfold utauG; rw [hc]
  have hT : TG y = TG y' := by unfold TG; rw [hal]
  have hp : pairSumG y = pairSumG y' := by unfold pairSumG; simp only [hal, hXv]
  have hf : ∀ n, fvalG P y n = fvalG P y' n := by
    intro n; cases n <;> simp only [fvalG, hXv, hu, hT, hp, hal]
  have hl : ∀ i j, linkG y i j = linkG y' i j := by
    intro i j; unfold linkG; simp only [hXv, hu, hal, hc]
  have hG : GG y = GG y' := by
    unfold GG; rw [hc, hal]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [hX i j h]
    · rfl
  have hz : ∀ p Z, zvalG y p Z = zvalG y' p Z := by intro p Z; unfold zvalG; simp only [hXv]
  unfold RG QdG
  simp only [hf, hz, hl, hal, hXv, hT, hG]

lemma quad_nonneg_ldl (Z : Fin 24 → Fin 24 → ℚ) (M : Matrix (Fin 24) (Fin 24) ℚ) (d : Fin 24 → ℚ)
    (hd : ∀ k, 0 ≤ d k) (hZ : ∀ i j, Z i j = ∑ k, M i k * d k * M j k) (v : Fin 24 → ℝ) :
    0 ≤ ∑ i, ∑ j, v i * (Z i j : ℝ) * v j := by
  have : ∑ i, ∑ j, v i * (Z i j : ℝ) * v j = ∑ k, (d k : ℝ) * (∑ i, v i * (M i k : ℝ)) ^ 2 := by
    calc ∑ i, ∑ j, v i * (Z i j : ℝ) * v j
        = ∑ i, ∑ j, ∑ k, (d k : ℝ) * (v i * (M i k : ℝ) * (v j * (M j k : ℝ))) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hZ]; push_cast
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ i, ∑ k, ∑ j, (d k : ℝ) * (v i * (M i k : ℝ) * (v j * (M j k : ℝ))) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, (d k : ℝ) * (v i * (M i k : ℝ) * (v j * (M j k : ℝ))) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
  rw [this]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (by exact_mod_cast hd k) (sq_nonneg _)

/-! ### The identity gives the main inequality -/

theorem main_of_testE (P : RowPQ) (D : RowDataQ) (h : TestE P D) (y : Y) (hs : Stat y) :
    Qd P.toReal D.toReal y ≤ P.toReal.gamma - T y + P.toReal.s * G y := by
  obtain ⟨B, E, M, hBE, A, hA, hid, L, Pexp, hdom⟩ := h
  set v : Var → ℝ := fun w => match w with
    | Sum.inl f => ∑ kb, (E f kb : ℝ) * y.c kb.1 kb.2
    | Sum.inr (Sum.inl r) => y.al r
    | Sum.inr (Sum.inr p) => y.X p.1.1 p.1.2
  have hmap := map_RG (aeval v) P D (yPoly B)
  rw [hid] at hmap
  have hy : RG P D ((yPoly B).map (aeval v)) = RG P D y.toG := by
    apply RG_congr
    · funext j a
      simp only [YG.map, yPoly, Y.toG, map_sum, map_mul, aeval_C, aeval_X, algebraMap_real]
      exact (elim_eq B E M hBE y hs (j, a)).symm
    · funext r; simp [YG.map, yPoly, Y.toG, v]
    · intro i j hij; simp [YG.map, yPoly, Y.toG, hij, v]
  rw [hy, RG_real] at hmap
  set zv : Option Var → ℝ := fun o => match o with
    | none => 1
    | some w => v w
  have hq := quad_nonneg_chol A hA L _ (zpow_nonneg (by norm_num) _) hdom zv
  have heq : aeval v (∑ a, ∑ b, C (A a b) * zP a * zP b) = ∑ a, ∑ b, zv a * (A a b : ℝ) * zv b := by
    simp only [map_sum, map_mul, aeval_C, algebraMap_real]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hz : ∀ o, aeval v (zP o) = zv o := by
      intro o; cases o <;> simp [zP, zv]
    rw [hz, hz]; ring
  rw [heq] at hmap
  linarith

/-- `CheckA` from the check `CheckAC` on the rational coefficients and `ŝ ≥ 0`. -/
theorem checkA_of_coeff (P : RowPQ) (D : RowDataQ) (hs : 0 ≤ P.toReal.s) (h : CheckAC P D) :
    CheckA P.toReal D.toReal where
  s_nn := hs
  prods_nn := by
    intro x hx
    simp only [RowDataQ.toReal, List.mem_map] at hx
    obtain ⟨x', hx', rfl⟩ := hx
    show (0 : ℝ) ≤ (x'.2.2 : ℝ); exact_mod_cast h.prods_nn x' hx'
  prods_ok := by
    intro x hx
    simp only [RowDataQ.toReal, List.mem_map] at hx
    obtain ⟨x', hx', rfl⟩ := hx
    exact h.prods_ok x' hx'
  zs_psd := by
    intro z hz v
    simp only [RowDataQ.toReal, List.mem_map] at hz
    obtain ⟨z', hz', rfl⟩ := hz
    obtain ⟨M, d, hd, hZ⟩ := h.zs_ldl z' hz'
    exact quad_nonneg_ldl z'.2.2 M d hd hZ v
  zs_ok := by
    intro z hz
    simp only [RowDataQ.toReal, List.mem_map] at hz
    obtain ⟨z', hz', rfl⟩ := hz
    exact h.zs_ok z' hz'
  cs_nn := by
    intro w hw
    simp only [RowDataQ.toReal, List.mem_map] at hw
    obtain ⟨w', hw', rfl⟩ := hw
    show (0 : ℝ) ≤ (w'.2.2 : ℝ); exact_mod_cast h.cs_nn w' hw'
  main := main_of_testE P D h.testE

end D4Packing.Capture.Files
