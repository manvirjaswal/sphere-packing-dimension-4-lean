/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Capture.MidRangeDegrees
import D4Packing.Capture.Perron
import D4Packing.Capture.LowRangeCoeffs

/-!
# Soundness of the rational coefficient check for a class B certificate

The finite conditions in `CheckBC`, defined in `D4Packing.StatementDefs`, give the
real inequalities in `CheckB` for Proposition 5.3.
-/

open scoped RealInnerProductSpace
open Finset MvPolynomial Matrix

namespace D4Packing.Capture.Files

lemma inner_FB_Om (k l : Fin 4) (hkl : k < l) (r : Fin 24) (a : Fin 3) :
    ⟪FB r a, Om k l (U r)⟫ = (omQB k l r a : ℝ) := by
  rw [inner_eq]
  simp only [FB, U, Om, PiLp.toLp_apply, omQB, Fin.sum_univ_four]
  push_cast
  fin_cases k <;> fin_cases l <;> simp at hkl ⊢ <;> ring

lemma statB_mulVec (x : XB) (hs : StatB x) :
    (SmatB.map (Rat.castHom ℝ)) *ᵥ (fun ra => x.τ ra.1 ra.2) = 0 := by
  funext kl
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, SmatB, Pi.zero_apply]
  split_ifs with h
  · have := hs kl.1 kl.2 h
    rw [Fintype.sum_prod_type]
    simp only [Rat.coe_castHom, ← inner_FB_Om kl.1 kl.2 h]
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => mul_comm _ _
  · simp

lemma elimB_eq (B : Matrix (Fin 24 × Fin 3) (Fin 66) ℚ) (E : Matrix (Fin 66) (Fin 24 × Fin 3) ℚ)
    (M : Matrix (Fin 24 × Fin 3) (Fin 4 × Fin 4) ℚ) (hBE : 1 - B * E = M * SmatB) (x : XB)
    (hs : StatB x) (ra) :
    x.τ ra.1 ra.2 = ∑ f, (B ra f : ℝ) * ∑ kb, (E f kb : ℝ) * x.τ kb.1 kb.2 := by
  set cv : Fin 24 × Fin 3 → ℝ := fun ra => x.τ ra.1 ra.2 with hcv
  have hS : (SmatB.map (Rat.castHom ℝ)) *ᵥ cv = 0 := statB_mulVec x hs
  have key : (B.map (Rat.castHom ℝ)) *ᵥ ((E.map (Rat.castHom ℝ)) *ᵥ cv) = cv := by
    have h1 :
        ((1 - B * E).map (Rat.castHom ℝ)) *ᵥ cv = ((M * SmatB).map (Rat.castHom ℝ)) *ᵥ cv := by
      rw [hBE]
    rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, hS, Matrix.mulVec_zero,
      Matrix.map_sub _ (fun a b => map_sub _ a b),
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.sub_mulVec, Matrix.one_mulVec,
          Matrix.map_mul,
      ← Matrix.mulVec_mulVec, sub_eq_zero] at h1
    exact h1.symm
  rw [show x.τ ra.1 ra.2 = cv ra from rfl, ← key]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Rat.coe_castHom]
  rfl

lemma pow2neg_nn (e : Int) : 0 ≤ pow2neg e := by unfold pow2neg; split_ifs <;> positivity

set_option maxRecDepth 100000 in
lemma edgesB_adj : ∀ p : Fin 96,
    Adj (Fin.ofNat 24 (edgesB.getD p (0, 0)).1) (Fin.ofNat 24 (edgesB.getD p (0, 0)).2) := by decide

theorem checkB_of_coeff (T0 T1 : ℚ) (d : BFile) (h : CheckBC T0 T1 d) :
    ∃ β0 β1 β2 : ℝ, CheckB (T0 : ℝ) (T1 : ℝ) (d.toBData β0 β1 β2) := by
  obtain ⟨B, E, M, hBE, R, hR, hh, hid, dv, β0, β1, β2, hdv, hb1, hb2, hrow, hemp⟩ := h.test
  refine ⟨β0, β1, β2, ?_⟩
  exact {
    S_nn := fun x => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (by exact_mod_cast pow2neg_nn _)
    grams_nn := by
      intro g hg x
      simp only [BFile.toBData, List.mem_cons, List.mem_nil_iff, or_false] at hg
      rcases hg with rfl | rfl <;>
      exact mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by exact_mod_cast pow2neg_nn _)
    grams_ok := by
      intro g hg
      simp only [BFile.toBData, List.mem_cons, List.mem_nil_iff, or_false] at hg
      rcases hg with rfl | rfl <;> trivial
    wts_nn := by
      intro w hw
      simp only [BFile.toBData, List.mem_flatMap, List.mem_map, List.mem_range] at hw
      obtain ⟨p, hp, r, hr, rfl⟩ := hw
      exact mul_nonneg (by exact_mod_cast h.w_nn p hp r hr) (by exact_mod_cast pow2neg_nn _)
    wts_ok := by
      intro w hw
      simp only [BFile.toBData, List.mem_flatMap, List.mem_map, List.mem_range] at hw
      obtain ⟨p, hp, r, hr, rfl⟩ := hw
      exact ⟨edgesB_adj ⟨p, hp⟩, edgesB_adj ⟨r, hr⟩⟩
    prods_nn := by
      intro p hp
      simp only [BFile.toBData, List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl <;>
      exact mul_nonneg (by exact_mod_cast h.z_nn _ (by norm_num)) (by exact_mod_cast pow2neg_nn _)
    prods_ok := by
      intro p hp
      simp only [BFile.toBData, List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> exact ⟨trivial, trivial⟩
    β1_nn := by show (0 : ℝ) ≤ (β1 : ℝ); exact_mod_cast hb1
    β2_nn := by show (0 : ℝ) ≤ (β2 : ℝ); exact_mod_cast hb2
    main := by
      intro x hV hS
      set v : VarB → ℝ := fun w => match w with
        | Sum.inl i => x.n i
        | Sum.inr f => ∑ kb, (E f kb : ℝ) * x.τ kb.1 kb.2
      have hx : (xPoly B).map (aeval v) = x.toG := by
        simp only [XBG.map, xPoly, XB.toG, map_sum, map_mul, aeval_C, aeval_X, algebraMap_real]
        congr 1
        funext i a
        exact (elimB_eq B E M hBE x hS (i, a)).symm
      have hmap := congrArg (aeval v) hid
      rw [map_sub, aeval_C, algebraMap_real, map_PhiG, hx, PhiG_real x T0 T1 d β0 β1 β2] at hmap
      simp only [map_add, map_sum, map_mul, aeval_C, algebraMap_real, map_mBG, map_gV, hx,
        gV_real, mBG_real]
        at hmap
      have hg0 : ∀ i, x.n i ^ 2 + 2 * x.n i + ∑ a, x.τ i a ^ 2 = 0 := hV
      simp only [hg0, mul_zero, Finset.sum_const_zero, add_zero] at hmap
      have hp := perron_bound R hR dv hdv (betaDeg β0 β1 β2) hrow (fun a => mB x a.val)
      have hdeg := deg_bound x β0 β1 β2 (by exact_mod_cast hb1) (by exact_mod_cast hb2)
      have hcast : ∀ a : Fin 4162, ((betaDeg β0 β1 β2 a : ℚ) : ℝ) =
          (if a.val = 0 then (β0 : ℝ) else if a.val ≤ 90 then (β1 : ℝ) else (β2 : ℝ)) := by
        intro a; unfold betaDeg; split_ifs <;> rfl
      simp only [hcast] at hp
      show -((β0 : ℝ) + β1 * MB x + β2 * MB x ^ 2) ≤ (d.nu : ℝ) - PhiB T0 T1 (d.toBData β0 β1 β2) x
      rw [hmap]
      linarith
    empty := by
      show (d.nu : ℝ) + β0 + β1 * T1 + β2 * T1 ^ 2 < 0
      exact_mod_cast hemp }

end D4Packing.Capture.Files
