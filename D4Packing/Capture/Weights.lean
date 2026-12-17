/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Capture.SquareSums
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Nonnegativity of the multipliers' weights

The acceptance predicate `WeightOK` in `D4Packing.StatementDefs` gives a nonnegative
weight on the configurations of Proposition 5.7.
-/

namespace D4Packing.Capture.Files

open MvPolynomial SA Matrix
open scoped RealInnerProductSpace

local notation "aQ" => (1003 / 2000 : ℚ)

/-! ### Nonnegativity at unit vectors with pairwise inner products `≤ a` -/

lemma map_esymm' {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (s : Multiset R) (n : ℕ) :
    f (s.esymm n) = (s.map f).esymm n := by
  unfold Multiset.esymm
  rw [map_multiset_sum, Multiset.map_map, Multiset.powersetCard_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun t _ => ?_
  simp [map_multiset_prod]

lemma esymm_nonneg' (s : Multiset ℝ) (h : ∀ x ∈ s, 0 ≤ x) (n : ℕ) : 0 ≤ s.esymm n := by
  unfold Multiset.esymm
  refine Multiset.sum_nonneg fun y hy => ?_
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hy
  exact Multiset.prod_nonneg fun z hz => h z (Multiset.mem_of_le
      (Multiset.mem_powersetCard.mp ht).1 hz)

lemma inner_ge (u v : E4) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : -1 ≤ ⟪u, v⟫ := by
  have := abs_real_inner_le_norm u v
  rw [hu, hv, mul_one] at this
  exact (abs_le.mp this).1

lemma edge_nonneg (u v : E4) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hc : ⟪u, v⟫ ≤ capA) :
    0 ≤ (⟪u, v⟫ + 1) * ((1003 / 2000 : ℝ) - ⟪u, v⟫) := by
  have := inner_ge u v hu hv
  unfold capA at hc
  exact mul_nonneg (by linarith) (by linarith)

lemma aeval_edgeF {σ : Type} (x : σ → ℝ) (i : σ) :
    aeval x (edgeF i) = (x i + 1) * ((1003 / 2000 : ℝ) - x i) := by
  unfold edgeF
  simp only [map_mul, map_add, map_sub, aeval_X, map_one, aeval_C, algebraMap_real]
  norm_num

lemma det_gram_nonneg {n : ℕ} (v : Fin n → E4) : 0 ≤ (gram ℝ v).det :=
  (posSemidef_gram ℝ v).det_nonneg

lemma tri3_gram (u v w : E4) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    tri3 ⟪u, v⟫ ⟪u, w⟫ ⟪v, w⟫ = gram ℝ ![u, v, w] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tri3, gram, hu, hv, hw, real_inner_comm]

lemma aeval_tri3_det {σ : Type} (x : σ → ℝ) (a b c : MvPolynomial σ ℚ) :
    aeval x (tri3 a b c).det = (tri3 (aeval x a) (aeval x b) (aeval x c)).det := by
  rw [show aeval x (tri3 a b c).det = (aeval x).toRingHom (tri3 a b c).det from rfl,
      RingHom.map_det]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tri3]

/-- Every allowed weight of family 3 is `≥ 0` at three unit vectors with pairwise inner products
`≤ a`. -/
lemma allowed3_nonneg (w1 w2 w3 : E4) (h1 : ‖w1‖ = 1) (h2 : ‖w2‖ = 1) (h3 : ‖w3‖ = 1)
    (c12 : ⟪w1, w2⟫ ≤ capA) (c13 : ⟪w1, w3⟫ ≤ capA) (c23 : ⟪w2, w3⟫ ≤ capA) :
    ∀ g ∈ allowed3, 0 ≤ aeval ![⟪w1, w2⟫, ⟪w1, w3⟫, ⟪w2, w3⟫] g := by
  intro g hg
  simp only [allowed3, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.not_mem_nil,
    or_false] at hg
  rcases hg with (rfl | rfl) | ⟨c, -, rfl⟩
  · simp
  · rw [T3P, aeval_tri3_det]
    simp only [aeval_X]
    show 0 ≤ (tri3 ⟪w1, w2⟫ ⟪w1, w3⟫ ⟪w2, w3⟫).det
    rw [tri3_gram w1 w2 w3 h1 h2 h3]
    exact det_gram_nonneg _
  · rw [show aeval ![⟪w1, w2⟫, ⟪w1, w3⟫, ⟪w2, w3⟫] _ =
      (aeval ![⟪w1, w2⟫, ⟪w1, w3⟫, ⟪w2, w3⟫]).toRingHom _ from rfl,
      map_esymm']
    refine esymm_nonneg' _ (fun y hy => ?_) _
    simp only [Multiset.map_coe, Multiset.mem_coe, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;>
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_edgeF, Matrix.cons_val_zero,
        Matrix.cons_val_one,
        Matrix.cons_val_two]
      first
        | exact edge_nonneg _ _ h1 h2 c12
        | exact edge_nonneg _ _ h1 h3 c13
        | exact edge_nonneg _ _ h2 h3 c23

lemma aeval_T4P_det (x : Fin 6 → ℝ) :
    aeval x T4P.det =
        (!![1, x 0, x 1, x 2; x 0, 1, x 3, x 4; x 1, x 3, 1, x 5; x 2, x 4, x 5, 1]).det := by
  rw [show aeval x T4P.det = (aeval x).toRingHom T4P.det from rfl, RingHom.map_det]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T4P]

lemma t4_gram (u v w z : E4) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hz : ‖z‖ = 1) :
    (!![1, ⟪u, v⟫, ⟪u, w⟫, ⟪u, z⟫; ⟪u, v⟫, 1, ⟪v, w⟫, ⟪v, z⟫; ⟪u, w⟫, ⟪v, w⟫, 1, ⟪w, z⟫;
      ⟪u, z⟫, ⟪v, z⟫, ⟪w, z⟫, 1] : Matrix (Fin 4) (Fin 4) ℝ) = gram ℝ ![u, v, w, z] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gram, hu, hv, hw, hz, real_inner_comm]

/-- Every allowed weight of family 4 is `≥ 0` at four unit vectors with pairwise inner products
`≤ a`. -/
lemma allowed4_nonneg (w1 w2 w3 w4 : E4) (h1 : ‖w1‖ = 1) (h2 : ‖w2‖ = 1) (h3 : ‖w3‖ = 1)
    (h4 : ‖w4‖ = 1)
    (c12 : ⟪w1, w2⟫ ≤ capA) (c13 : ⟪w1, w3⟫ ≤ capA) (c14 : ⟪w1, w4⟫ ≤ capA)
    (c23 : ⟪w2, w3⟫ ≤ capA) (c24 : ⟪w2, w4⟫ ≤ capA) (c34 : ⟪w3, w4⟫ ≤ capA) :
    ∀ g ∈ allowed4, 0 ≤ aeval ![⟪w1, w2⟫, ⟪w1, w3⟫, ⟪w1, w4⟫, ⟪w2, w3⟫, ⟪w2, w4⟫, ⟪w3, w4⟫] g := by
  set x : Fin 6 → ℝ := ![⟪w1, w2⟫, ⟪w1, w3⟫, ⟪w1, w4⟫, ⟪w2, w3⟫, ⟪w2, w4⟫, ⟪w3, w4⟫] with hx
  intro g hg
  simp only [allowed4, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.not_mem_nil,
    or_false] at hg
  rcases hg with ((rfl | rfl) | ⟨c, -, rfl⟩) | ⟨c, -, rfl⟩
  · simp
  · rw [aeval_T4P_det]
    show 0 ≤ (!![1, ⟪w1, w2⟫, ⟪w1, w3⟫,
      ⟪w1, w4⟫; ⟪w1, w2⟫, 1, ⟪w2, w3⟫, ⟪w2, w4⟫; ⟪w1, w3⟫, ⟪w2, w3⟫, 1, ⟪w3, w4⟫;
      ⟪w1, w4⟫, ⟪w2, w4⟫, ⟪w3, w4⟫, 1] : Matrix (Fin 4) (Fin 4) ℝ).det
    rw [t4_gram w1 w2 w3 w4 h1 h2 h3 h4]
    exact det_gram_nonneg _
  · rw [show aeval x _ = (aeval x).toRingHom _ from rfl, map_esymm']
    refine esymm_nonneg' _ (fun y hy => ?_) _
    simp only [Multiset.map_coe, Multiset.mem_coe, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_edgeF]
      first
        | exact edge_nonneg _ _ h1 h2 c12
        | exact edge_nonneg _ _ h1 h3 c13
        | exact edge_nonneg _ _ h1 h4 c14
        | exact edge_nonneg _ _ h2 h3 c23
        | exact edge_nonneg _ _ h2 h4 c24
        | exact edge_nonneg _ _ h3 h4 c34
  · rw [show aeval x _ = (aeval x).toRingHom _ from rfl, map_esymm']
    refine esymm_nonneg' _ (fun y hy => ?_) _
    simp only [minors4, Multiset.map_coe, Multiset.mem_coe, List.map_cons,
      List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;>
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_tri3_det, aeval_X]
      first
        | (show 0 ≤ (tri3 ⟪w1, w2⟫ ⟪w1, w3⟫ ⟪w2, w3⟫).det
           rw [tri3_gram w1 w2 w3 h1 h2 h3]; exact det_gram_nonneg _)
        | (show 0 ≤ (tri3 ⟪w1, w2⟫ ⟪w1, w4⟫ ⟪w2, w4⟫).det
           rw [tri3_gram w1 w2 w4 h1 h2 h4]; exact det_gram_nonneg _)
        | (show 0 ≤ (tri3 ⟪w1, w3⟫ ⟪w1, w4⟫ ⟪w3, w4⟫).det
           rw [tri3_gram w1 w3 w4 h1 h3 h4]; exact det_gram_nonneg _)
        | (show 0 ≤ (tri3 ⟪w2, w3⟫ ⟪w2, w4⟫ ⟪w3, w4⟫).det
           rw [tri3_gram w2 w3 w4 h2 h3 h4]; exact det_gram_nonneg _)

/-! ### An accepted weight is `≥ 0` -/

lemma weight_nonneg_of {σ : Type} (allowed : List (MvPolynomial σ ℚ)) (x : σ → ℝ)
    (hA : ∀ g ∈ allowed, 0 ≤ aeval x g) (P : MvPolynomial σ ℚ) (h : WeightOK allowed P) :
    0 ≤ aeval x P := by
  rcases h with rfl | ⟨c, hc, g, hg, rfl⟩
  · simp
  · rw [map_mul, aeval_C, algebraMap_real]
    exact mul_nonneg (by exact_mod_cast hc) (hA g hg)

lemma pev3_eq (w : SPoly) (x : Fin 3 → ℝ) : pev w [x 0, x 1, x 2] = aeval x (pevP3 w) := by
  rw [pevP3, (saHom_aeval x).map_pev]; simp [aeval_X]

lemma pev4_eq (w : SPoly) (x : Fin 6 → ℝ) :
    pev w [x 0, x 1, x 2, x 3, x 4, x 5] = aeval x (pevP4 w) := by
  rw [pevP4, (saHom_aeval x).map_pev]; simp [aeval_X]

lemma pev1_eq (w : SPoly) : pev w [(0 : ℝ)] = aeval (fun _ : Fin 1 => (0 : ℝ)) (pevP1 w) := by
  rw [pevP1, (saHom_aeval _).map_pev]; simp []

end D4Packing.Capture.Files
