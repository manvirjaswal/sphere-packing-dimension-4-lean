/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Flags.Scalar.IntegralTest

/-!
# Real values of the integer polynomials of the test of (2.5)

The value at a real point of the integer polynomials of `IntegralTest` (coefficient lists, lowest
degree first), its behavior under the list operations, and the exact division by `1 − X`. These are
used to compare the rounded integer coefficients of the test with the exact coefficients of `R_*`
and `J_*` of Appendix A.3.
-/

namespace D4Packing.Scalar.Dep

open Finset

theorem lsum_range {M : Type} [AddCommMonoid M] (f : ℕ → M) : ∀ n : ℕ,
    ((List.range n).map f).sum = ∑ i ∈ range n, f i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, lsum_range f n, sum_range_succ]
    simp

/-- The value of an integer coefficient list at a real point. -/
noncomputable def evZ : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: l, x => c + x * evZ l x

@[simp] theorem evZ_nil (x : ℝ) : evZ [] x = 0 := rfl
@[simp] theorem evZ_cons (c : ℤ) (l : List ℤ) (x : ℝ) : evZ (c :: l) x = c + x * evZ l x := rfl

theorem evZ_padd (x : ℝ) : ∀ l m : List ℤ, evZ (padd l m) x = evZ l x + evZ m x
  | [], m => by simp [padd]
  | a :: l, [] => by simp [padd]
  | a :: l, b :: m => by simp only [padd, evZ_cons, evZ_padd x l m]; push_cast; ring

theorem evZ_psmul (x : ℝ) (c : ℤ) : ∀ l : List ℤ, evZ (psmul c l) x = c * evZ l x
  | [] => by simp [psmul]
  | a :: l => by
    have := evZ_psmul x c l
    simp only [psmul, List.map_cons, evZ_cons] at this ⊢
    rw [this]; push_cast; ring

theorem evZ_pmul (x : ℝ) : ∀ l m : List ℤ, evZ (pmul l m) x = evZ l x * evZ m x
  | [], m => by simp [pmul]
  | a :: l, m => by
    simp only [pmul, evZ_padd, evZ_psmul, evZ_cons, evZ_pmul x l m]
    push_cast; ring

theorem evZ_ppow (x : ℝ) (l : List ℤ) : ∀ n : ℕ, evZ (ppow l n) x = evZ l x ^ n
  | 0 => by simp [ppow]
  | n + 1 => by rw [ppow, evZ_pmul, evZ_ppow x l n, pow_succ]

theorem evZ_append (x : ℝ) : ∀ l m : List ℤ, evZ (l ++ m) x = evZ l x + x ^ l.length * evZ m x
  | [], m => by simp
  | a :: l, m => by
    simp only [List.cons_append, evZ_cons, evZ_append x l m, List.length_cons, pow_succ]; ring

theorem evZ_replicate_zero (x : ℝ) : ∀ k : ℕ, evZ (List.replicate k 0) x = 0
  | 0 => by simp
  | k + 1 => by simp [List.replicate_succ, evZ_replicate_zero x k]

theorem evZ_pmon (x : ℝ) (k : ℕ) : evZ (pmon k) x = x ^ k := by
  unfold pmon
  rw [evZ_append, evZ_replicate_zero, List.length_replicate]
  simp

theorem evZ_replicate_one (x : ℝ) : ∀ i : ℕ, evZ (List.replicate i 1) x = ∑ k ∈ range i, x ^ k
  | 0 => by simp
  | i + 1 => by
    rw [List.replicate_succ, evZ_cons, evZ_replicate_one x i, sum_range_succ', mul_sum]
    push_cast
    rw [add_comm]
    congr 1
    apply sum_congr rfl; intro k _; ring

theorem evZ_foldl_padd (x : ℝ) : ∀ (L : List (List ℤ)) (init : List ℤ),
    evZ (L.foldl padd init) x = evZ init x + (L.map fun p => evZ p x).sum
  | [], init => by simp
  | p :: L, init => by
    rw [List.foldl_cons, evZ_foldl_padd x L, evZ_padd, List.map_cons, List.sum_cons]; ring

theorem evZ_map_range (x : ℝ) (f : ℕ → ℤ) : ∀ m : ℕ,
    evZ ((List.range m).map f) x = ∑ k ∈ range m, (f k : ℝ) * x ^ k
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.map_append, evZ_append, evZ_map_range x f m, sum_range_succ]
    simp; ring

theorem evZ_eq_sum (x : ℝ) : ∀ l : List ℤ, evZ l x = ∑ k ∈ range l.length, (coef l k : ℝ) * x ^ k
  | [] => by simp
  | a :: l => by
    rw [evZ_cons, evZ_eq_sum x l, List.length_cons, sum_range_succ', mul_sum]
    simp only [coef, List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    apply sum_congr rfl; intro k _; ring

/-- A coefficientwise bound `f c ≤ κ c` passes to values at `x ≥ 0`. -/
theorem evZ_map_le (f : ℤ → ℤ) (κ : ℝ) (hf : ∀ c : ℤ, (f c : ℝ) ≤ κ * c) {x : ℝ} (hx : 0 ≤ x) :
    ∀ l : List ℤ, evZ (l.map f) x ≤ κ * evZ l x
  | [] => by simp
  | a :: l => by
    have ih := evZ_map_le f κ hf hx l
    simp only [List.map_cons, evZ_cons]
    have := hf a
    nlinarith [mul_le_mul_of_nonneg_left ih hx]

/-- Exact division by `1 − X`: if the coefficients sum to zero, `(1 − x) · divOneSubX l = l`. -/
theorem evZ_divOneSubX (x : ℝ) (l : List ℤ) (h : evZ l 1 = 0) :
    (1 - x) * evZ (divOneSubX l) x = evZ l x := by
  -- the prefix sums `Q m = Σ_{i<m} lᵢ` are the coefficients of the quotient
  set Q : ℕ → ℝ := fun m => ∑ i ∈ range m, (coef l i : ℝ) with hQ
  have key : ∀ m : ℕ, (1 - x) * ∑ k ∈ range m, Q (k + 1) * x ^ k =
      ∑ k ∈ range m, (coef l k : ℝ) * x ^ k - Q m * x ^ m := by
    intro m
    induction m with
    | zero => simp [hQ]
    | succ m ih =>
      rw [sum_range_succ, mul_add, ih, sum_range_succ]
      simp only [hQ, sum_range_succ]
      ring
  have hd : evZ (divOneSubX l) x = ∑ k ∈ range (l.length - 1), Q (k + 1) * x ^ k := by
    unfold divOneSubX
    rw [evZ_map_range]
    apply sum_congr rfl
    intro k _
    simp only [hQ, lsum_range]
    push_cast
    rfl
  have hs : evZ l 1 = Q l.length := by
    rw [evZ_eq_sum]; simp [hQ]
  rcases Nat.eq_zero_or_pos l.length with h0 | hpos
  · rw [List.length_eq_zero_iff] at h0; subst h0; simp [divOneSubX]
  · obtain ⟨m, hm⟩ : ∃ m, l.length = m + 1 := ⟨l.length - 1, by omega⟩
    rw [hd, hm, Nat.add_sub_cancel, key m, evZ_eq_sum x l, hm, sum_range_succ]
    rw [hs, hm] at h
    simp only [hQ, sum_range_succ] at h
    have : Q m = -(coef l m : ℝ) := by simp only [hQ]; linarith
    rw [this]; ring

end D4Packing.Scalar.Dep
