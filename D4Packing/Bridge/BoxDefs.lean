/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Bridge.GridTri
import D4Packing.Bridge.Sorted

/-!
# The box bounds of Section D.5

Properties of the order multipliers, the rational residuals, and narrowing of ranges.
The definitions of the box test are in `D4Packing.StatementDefs`.
-/

namespace D4Packing.Bridge
open Polynomial Finset
noncomputable section
open Classical

/-! ### The order multipliers -/


/-- The order terms of item (b): `Σ_i o_i ε_i = −Σ_l μ_l (ε_{l+1} − ε_l) ≤ 0` on nondecreasing
sequences. -/
theorem ordO_sum_nonpos (u : Fin 11 → ℝ) (hu : ∀ l, 0 ≤ u l) (ε : Fin 12 → ℝ) (hε : Monotone ε) :
    ∑ i, ordO u i * ε i ≤ 0 := by
  have e1 :
      ∑ i : Fin 12, Fin.snoc (α := fun _ => ℝ) u 0 i * ε i = ∑ l : Fin 11, u l * ε l.castSucc := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero]
  have e2 :
      ∑ i : Fin 12, Fin.cons (α := fun _ => ℝ) 0 u i * ε i = ∑ l : Fin 11, u l * ε l.succ := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add]
  have e3 : ∑ i, ordO u i * ε i = ∑ l : Fin 11, u l * (ε l.castSucc - ε l.succ) := by
    unfold ordO
    simp only [sub_mul, Finset.sum_sub_distrib, e1, e2, mul_sub]
  rw [e3]
  refine Finset.sum_nonpos fun l _ => ?_
  have hls : l.castSucc ≤ l.succ := by
    rw [Fin.le_def]; simp
  have := hε hls
  nlinarith [hu l]

theorem ordO_cast (u : Fin 11 → ℚ) (i : Fin 12) :
    ((ordO u i : ℚ) : ℝ) = ordO (fun l => (u l : ℝ)) i := by
  unfold ordO
  rw [Rat.cast_sub]
  congr 1
  · refine Fin.lastCases ?_ (fun l => ?_) i
    · rw [Fin.snoc_last, Fin.snoc_last, Rat.cast_zero]
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
  · refine Fin.cases ?_ (fun l => ?_) i <;> simp

/-! ### The multipliers and the residuals of a box -/

theorem zonP_eval (K : ℕ) (z : ℕ → ℚ) (t : ℝ) :
    ((zonP K z).map (algebraMap ℚ ℝ)).eval t = ∑ k ∈ Finset.Icc 1 K, (z k : ℝ) * Zk k t := by
  unfold zonP
  rw [Polynomial.map_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.map_mul, map_C, Chebyshev.map_U, eval_mul, eval_C, eq_ratCast,
      ← (Uk_eq_eval t k).1]
  unfold Zk
  push_cast
  ring

theorem polyA_eval (m : BoxMult) (t : ℝ) :
    (toR (polyA m)).eval t
      = hfun t - ∑ k ∈ Finset.Icc 1 m.K,
          (m.z k : ℝ) * Zk k t + ((m.whi : ℝ) - (m.wlo : ℝ)) * (1 + t) := by
  have a1 := hP_eval t
  have a2 := zonP_eval m.K m.z t
  unfold toR at a1 ⊢
  unfold polyA
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    map_C, map_X, eval_add, eval_sub, eval_mul, eval_C, eval_one, eval_X, eq_ratCast, a1, a2]
  push_cast
  ring

theorem polyB_eval (m : BoxMult) (r : ℚ) (t : ℝ) :
    (toR (polyB m r)).eval t
      = hfun t - ∑ k ∈ Finset.Icc 1 m.K,
          (m.z k : ℝ) * Zk k t - (m.wE : ℝ) / 4 * (t - (r : ℝ)) ^ 2 := by
  have a1 := hP_eval t
  have a2 := zonP_eval m.K m.z t
  unfold toR at a1 ⊢
  unfold polyB
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    map_C, map_X, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eq_ratCast, a1, a2]
  push_cast
  ring

theorem polyB_le (m : BoxMult) (hwE : 0 ≤ m.wE) {r : ℚ}
    (hr : r = -1 / 2 ∨ r = 0 ∨ r = 1 / 2) (t : ℝ) :
    (toR (polyB m r)).eval t
      ≤ hfun t - ∑ k ∈ Finset.Icc 1 m.K, (m.z k : ℝ) * Zk k t - (m.wE : ℝ) / 4 * dist3sq t := by
  rw [polyB_eval]
  have hw : (0 : ℝ) ≤ (m.wE : ℝ) / 4 := by
    have : (0 : ℝ) ≤ (m.wE : ℝ) := by exact_mod_cast hwE
    linarith
  have hd : dist3sq t ≤ (t - (r : ℝ)) ^ 2 := by
    unfold dist3sq
    rcases hr with h | h | h
    · rw [h]
      have : (t - ((-1 / 2 : ℚ) : ℝ)) ^ 2 = (t + 1 / 2) ^ 2 := by push_cast; ring
      rw [this]
      exact (min_le_left _ _).trans (min_le_left _ _)
    · rw [h]
      have : (t - ((0 : ℚ) : ℝ)) ^ 2 = t ^ 2 := by push_cast; ring
      rw [this]
      exact (min_le_left _ _).trans (min_le_right _ _)
    · rw [h]
      have : (t - ((1 / 2 : ℚ) : ℝ)) ^ 2 = (t - 1 / 2) ^ 2 := by push_cast; ring
      rw [this]
      exact min_le_right _ _
  have := mul_le_mul_of_nonneg_left hd hw
  linarith

/-! ### The grid values of a box (grid width 1/16000) -/

theorem ordFloor_le (o : ℚ) (j : ℤ) {ε : ℝ} (h1 : (j : ℝ) ≤ ε * 16000)
    (h2 : ε * 16000 ≤ (j : ℝ) + 1) :
    (ordFloor o j : ℝ) / 10 ^ 9 ≤ (o : ℝ) * ε := by
  have hf :
      ((ordFloor o j : ℤ) : ℚ) ≤ o * (((j + (if o < 0 then 1 else 0) : ℤ) : ℚ) / 16000) * 10 ^ 9 :=
    Int.floor_le _
  have hf' : ((ordFloor o j : ℤ) : ℝ)
      ≤ (o : ℝ) * ((((j + (if o < 0 then 1 else 0) : ℤ) : ℤ) : ℝ) / 16000) *
          10 ^ 9 := by exact_mod_cast hf
  rw [div_le_iff₀ (by norm_num)]
  refine hf'.trans ?_
  by_cases ho : o < 0
  · have hor : (o : ℝ) < 0 := by exact_mod_cast ho
    rw [ite_eq_left ho]
    push_cast
    nlinarith
  · have hor : (0 : ℝ) ≤ (o : ℝ) := by exact_mod_cast not_lt.mp ho
    rw [ite_eq_right ho]
    push_cast
    nlinarith

/-! ### The narrowing of the rank ranges -/


theorem cast_sum_ite (c : Fin 12 → Prop) [DecidablePred c] (f : Fin 12 → ℚ) :
    ((∑ j, (if c j then f j else 0) : ℚ) : ℝ) = ∑ j, if c j then (f j : ℝ) else 0 := by
  rw [Rat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem sum_gt_const (k : Fin 12) (c : ℝ) :
    ∑ l : Fin 12, (if l < k then c else 0) = (k : ℝ) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_gt_eq_Iio, Fin.card_Iio, nsmul_eq_mul]

theorem Narrow.hi_le {s0 s1 l u : ℚ} {lo hi : Fin 12 → ℚ} (h : Narrow s0 s1 l u lo hi) :
    ∀ i, hi i ≤ 13 / 100 := by
  induction h with
  | base =>
    intro i
    by_cases h10 : i = 10
    · simp only [h10, ↓reduceIte]; exact min_le_right _ _
    · simp only [h10, ↓reduceIte]; exact le_rfl
  | ordLo i j hji _ ih => exact ih
  | ordHi i j hij _ ih =>
    intro t
    by_cases ht : t = i
    · rw [ht, Function.update_self]; exact (min_le_left _ _).trans (ih i)
    · rw [Function.update_of_ne ht]; exact ih t
  | sumLo i _ ih => exact ih
  | sumHi i _ ih =>
    intro t
    by_cases ht : t = i
    · rw [ht, Function.update_self]; exact (min_le_left _ _).trans (ih i)
    · rw [Function.update_of_ne ht]; exact ih t

/-- The narrowing is sound ("each a consequence of the order and of `Σ ∈ [Σ₀, Σ₁]`", item (c)):
nondecreasing `ε_0 ≤ … ≤ ε_11` in `[0, 13/100]` with `ε_10 ∈ [l, u]` and `Σ₀ ≤ Σ_i ε_i ≤ Σ₁`
satisfy `lo_i ≤ ε_i ≤ hi_i`. -/
theorem Narrow.sound {s0 s1 l u : ℚ} {lo hi : Fin 12 → ℚ} (h : Narrow s0 s1 l u lo hi)
    (ε : Fin 12 → ℝ)
    (hm : Monotone ε) (h0 : ∀ i, 0 ≤ ε i ∧ ε i ≤ 13 / 100) (hl : (l : ℝ) ≤ ε 10)
    (hu : ε 10 ≤ (u : ℝ))
    (hs0 : (s0 : ℝ) ≤ ∑ i, ε i) (hs1 : ∑ i, ε i ≤ (s1 : ℝ)) :
    ∀ i, (lo i : ℝ) ≤ ε i ∧ ε i ≤ (hi i : ℝ) := by
  induction h with
  | base =>
    intro i
    by_cases h10 : i = 10
    · simp only [h10, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · rw [Rat.cast_max]; exact max_le hl (by simpa using (h0 10).1)
      · rw [Rat.cast_min]; exact le_min hu (by have := (h0 10).2; push_cast; linarith)
    · simp only [h10, ↓reduceIte]
      refine ⟨by simpa using (h0 i).1, by have := (h0 i).2; push_cast; linarith⟩
  | ordLo i j hji _ ih =>
    intro t
    by_cases ht : t = i
    · rw [ht, Function.update_self, Rat.cast_max]
      exact ⟨max_le (ih i).1 ((ih j).1.trans (hm hji)), (ih i).2⟩
    · rw [Function.update_of_ne ht]; exact ih t
  | ordHi i j hij _ ih =>
    intro t
    by_cases ht : t = i
    · rw [ht, Function.update_self, Rat.cast_min]
      exact ⟨(ih i).1, le_min (ih i).2 ((hm hij).trans (ih j).2)⟩
    · rw [Function.update_of_ne ht]; exact ih t
  | @sumLo lo hi i _ ih =>
    intro t
    by_cases ht : t = i
    · rw [ht, Function.update_self, Rat.cast_max]
      refine ⟨max_le (ih i).1 ?_, (ih i).2⟩
      have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      rw [Rat.cast_div, Rat.cast_sub, cast_sum_ite]
      push_cast
      rw [div_le_iff₀ hi1]
      have e1 : ∑ j, ε j = ∑ j, (if i < j then ε j else 0) + ∑ j, (if i < j then 0 else ε j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp
      have e2 : ∑ j, (if i < j then ε j else 0) ≤ ∑ j, if i < j then (hi j : ℝ) else 0 := by
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs
        · exact (ih j).2
        · exact le_rfl
      have e3 : ∑ j, (if i < j then 0 else ε j) ≤ ((i : ℝ) + 1) * ε i := by
        have e4 : ∑ j : Fin 12, (if i < j then 0 else ε j) ≤
            ∑ j : Fin 12, (ε i - if i < j then ε i else 0) := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs with hij
          · simp
          · simpa using hm (not_lt.mp hij)
        rw [Finset.sum_sub_distrib, sum_lt_const] at e4
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e4
        push_cast at e4
        linarith
      linarith
    · rw [Function.update_of_ne ht]; exact ih t
  | @sumHi lo hi i _ ih =>
    intro t
    by_cases ht : t = i
    · rw [ht, Function.update_self, Rat.cast_min]
      refine ⟨(ih i).1, le_min (ih i).2 ?_⟩
      have hi1 : (0 : ℝ) < 12 - (i : ℝ) := by
        have : ((i : ℕ) : ℝ) ≤ 11 := by exact_mod_cast (by omega : (i : ℕ) ≤ 11)
        linarith
      rw [Rat.cast_div, Rat.cast_sub, cast_sum_ite]
      push_cast
      rw [le_div_iff₀ hi1]
      have e1 : ∑ j, ε j = ∑ j, (if j < i then ε j else 0) + ∑ j, (if j < i then 0 else ε j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp
      have e2 : (∑ j, if j < i then (lo j : ℝ) else 0) ≤ ∑ j, (if j < i then ε j else 0) := by
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs
        · exact (ih j).1
        · exact le_rfl
      have e3 : (12 - (i : ℝ)) * ε i ≤ ∑ j, (if j < i then 0 else ε j) := by
        have e4 : ∑ j : Fin 12, (ε i - if j < i then ε i else 0) ≤
            ∑ j : Fin 12, (if j < i then 0 else ε j) := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs with hij
          · simp
          · simpa using hm (not_lt.mp hij)
        rw [Finset.sum_sub_distrib, sum_gt_const] at e4
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e4
        push_cast at e4
        linarith
      linarith
    · rw [Function.update_of_ne ht]; exact ih t

/-! ### The finite test of a box -/


end

end D4Packing.Bridge


namespace D4Packing.Bridge
noncomputable section

theorem BoxRaw.z_nonneg (r : BoxRaw) (k : ℕ) : 0 ≤ r.mult.z k := by
  show (0 : ℚ) ≤ (r.zn k : ℚ) / 10 ^ 9
  positivity

theorem BoxRaw.wE_nonneg (r : BoxRaw) : 0 ≤ r.mult.wE := by
  show (0 : ℚ) ≤ (r.wEn : ℚ) / 10 ^ 9
  positivity

theorem BoxRaw.wlo_nonneg (r : BoxRaw) : 0 ≤ r.mult.wlo := by
  show (0 : ℚ) ≤ (r.wlon : ℚ) / 10 ^ 9
  positivity

theorem BoxRaw.whi_nonneg (r : BoxRaw) : 0 ≤ r.mult.whi := by
  show (0 : ℚ) ≤ (r.whin : ℚ) / 10 ^ 9
  positivity

theorem BoxRaw.ord_nonneg (r : BoxRaw) (l : Fin 11) : 0 ≤ r.mult.ord l := by
  show (0 : ℚ) ≤ (r.ordn l : ℚ) / 10 ^ 9
  positivity

end

end D4Packing.Bridge
