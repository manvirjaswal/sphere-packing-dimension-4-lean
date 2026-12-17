/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Capture.MidRangeAlgebra

/-!
# The squares of the monomials, degree by degree

The step of the weighted row-sum bound in Section D.6 that the squares of the monomials of degree
`j` add up to at most `M^j`, `M = Σ_i (n_i² + |τ_i|²)`: the monomials of degree `1` are the 90 free
coordinates, all distinct (`freeTau_nodup`), and those of degree `2` are the products `x_v x_w` over
distinct pairs `v ≤ w` (`pairs2`).
-/

open Finset

namespace D4Packing.Capture.Files

lemma sum_range_getElem?_le {α : Type*} (l : List α) (g : α → ℝ) (hg : ∀ a, 0 ≤ g a) :
    ∀ K, ∑ j ∈ range K, (l[j]?).elim 0 g ≤ (l.map g).sum := by
  induction l with
  | nil => intro K; simp
  | cons a l ih =>
      intro K
      cases K with
      | zero => simp only [range_zero, sum_empty]; exact List.sum_nonneg (fun y hy => by
            obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy; exact hg z)
      | succ K =>
          rw [Finset.sum_range_succ']
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.elim_some, List.map_cons,
            List.sum_cons]
          linarith [ih K]

lemma filterMap_sum_le {β : Type*} (l : List ℕ) (c : ℕ → Prop) [DecidablePred c]
    (h : ℕ → β) (G : β → ℝ)
    (hG : ∀ b, 0 ≤ G b) :
    ((l.filterMap fun d => if c d then none else some (h d)).map G).sum ≤
    (l.map fun d => G (h d)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
      split_ifs
      · linarith [hG (h a)]
      · simp only [List.map_cons, List.sum_cons]; linarith

lemma freeTau_nodup :
    (freeTau.toList.map
        fun p : ℕ × ℕ => ((Fin.ofNat 24 p.1 : Fin 24), (Fin.ofNat 3 p.2 : Fin 3))).Nodup := by
  decide

lemma deg1_le (x : XB) : ∑ v ∈ range 90, xFree x v ^ 2 ≤ MB x := by
  have hsplit : ∑ v ∈ range 90, xFree x v ^ 2 = ∑ v ∈ range 24, xFree x v ^ 2 +
      ∑ u ∈ range 66, xFree x (24 + u) ^ 2 := by
    rw [show (90 : ℕ) = 24 + 66 from rfl, Finset.sum_range_add]
  have h1 : ∑ v ∈ range 24, xFree x v ^ 2 = ∑ i, x.n i ^ 2 := by
    rw [Finset.sum_range (fun v => xFree x v ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [xFree, i.isLt]
  have h2 : ∑ u ∈ range 66, xFree x (24 + u) ^ 2 ≤ ∑ i, ∑ a, x.τ i a ^ 2 := by
    set φ : ℕ × ℕ → Fin 24 × Fin 3 :=
        fun p => ((Fin.ofNat 24 p.1 : Fin 24), (Fin.ofNat 3 p.2 : Fin 3))
    set g : ℕ × ℕ → ℝ := fun p => x.τ (φ p).1 (φ p).2 ^ 2
    have he : ∀ u, xFree x (24 + u) ^ 2 = (freeTau.toList[u]?).elim 0 g := by
      intro u
      simp only [xFree, show ¬ (24 + u < 24) by omega, dite_false, Nat.add_sub_cancel_left,
        Array.getElem?_toList]
      rcases freeTau[u]? with _ | ⟨i, a⟩ <;> simp [g, φ]
    simp only [he]
    refine (sum_range_getElem?_le _ g (fun _ => sq_nonneg _) 66).trans ?_
    have hm :
        (freeTau.toList.map g).sum = ((freeTau.toList.map φ).map fun q => x.τ q.1 q.2 ^ 2).sum := by
      rw [List.map_map]; rfl
    rw [hm, ← List.sum_toFinset _ freeTau_nodup, ← Finset.sum_product']
    exact Finset.sum_le_univ_sum_of_nonneg (fun q => sq_nonneg _)
  unfold MB
  rw [Finset.sum_add_distrib, hsplit, h1]
  linarith

lemma list_range_sum (f : ℕ → ℝ) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ range n, f i
  | 0 => by simp
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, list_range_sum f n,
      Finset.sum_range_succ]; simp

lemma flatMap_map_sum {β : Type*} (F : ℕ → List β) (G : β → ℝ) : ∀ l : List ℕ,
    ((l.flatMap F).map G).sum = (l.map fun v => ((F v).map G).sum).sum
  | [] => by simp
  | a :: l => by rw [List.flatMap_cons, List.map_append, List.sum_append,
      flatMap_map_sum F G l]; simp

lemma pairs2_sum_le (x : XB) :
    (pairs2.toList.map fun p => (xFree x p.1 * xFree x p.2) ^ 2).sum ≤
    (∑ v ∈ range 90, xFree x v ^ 2) ^ 2 := by
  set s := ∑ v ∈ range 90, xFree x v ^ 2 with hsdef
  have key : ∀ v ∈ List.range 90,
      (((List.range (90 - v)).filterMap fun d => if d = 0 ∧ v < 24 then none else
      some (v, v + d)).map fun p => (xFree x p.1 * xFree x p.2) ^ 2).sum ≤ xFree x v ^ 2 * s := by
    intro v hv
    rw [List.mem_range] at hv
    refine (filterMap_sum_le _ _ (fun d => (v, v + d)) _ (fun _ => sq_nonneg _)).trans ?_
    rw [list_range_sum (fun d => (xFree x (v, v + d).1 * xFree x (v, v + d).2) ^ 2)]
    simp only [mul_pow]
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have : ∑ d ∈ range (90 - v), xFree x (v + d) ^ 2 = ∑ w ∈ Ico v 90, xFree x w ^ 2 := by
      rw [Finset.sum_Ico_eq_sum_range]
    rw [this]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (by intro w; simp only [Finset.mem_Ico, Finset.mem_range]; omega) (fun _ _ _ => sq_nonneg _)
  change (((List.range 90).flatMap fun v => (List.range (90 - v)).filterMap fun d =>
      if d = 0 ∧ v < 24 then none else some (v, v + d)).map fun p =>
      (xFree x p.1 * xFree x p.2) ^ 2).sum ≤ s ^ 2
  rw [flatMap_map_sum]
  refine (List.sum_le_sum key).trans ?_
  rw [list_range_sum (fun v => xFree x v ^ 2 * s), ← Finset.sum_mul, sq]

/-- The degree step of the weighted row-sum bound: with `β₁, β₂ ≥ 0`,
`Σ_a β_{deg a} m_a² ≤ β₀ + β₁M + β₂M²`. -/
theorem deg_bound (x : XB) (β0 β1 β2 : ℝ) (h1 : 0 ≤ β1) (h2 : 0 ≤ β2) :
    ∑ a : Fin 4162, (if a.val = 0 then β0 else if a.val ≤ 90 then β1 else β2) * mB x a.val ^ 2 ≤
      β0 + β1 * MB x + β2 * MB x ^ 2 := by
  rw [Fin.sum_univ_eq_sum_range
      (fun a => (if a = 0 then β0 else if a ≤ 90 then β1 else β2) * mB x a ^ 2) 4162]
  rw [Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive _ (show 0 ≤ 1 by norm_num) (show 1 ≤ 4162 by norm_num),
    ← Finset.sum_Ico_consecutive _ (show 1 ≤ 91 by norm_num) (show 91 ≤ 4162 by norm_num)]
  have e0 : ∑ a ∈ Ico 0 1, (if a = 0 then β0 else if a ≤ 90 then β1 else β2) * mB x a ^ 2 = β0 := by
    simp [mB]
  have e1 : ∑ a ∈ Ico 1 91, (if a = 0 then β0 else if a ≤ 90 then β1 else β2) * mB x a ^ 2 =
      β1 * ∑ v ∈ range 90, xFree x v ^ 2 := by
    rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    simp only [mB, show ¬ (1 + k = 0) by omega, show 1 + k ≤ 90 by omega, ite_false, ite_true,
      Nat.add_sub_cancel_left]
  have e2 : ∑ a ∈ Ico 91 4162, (if a = 0 then β0 else if a ≤ 90 then β1 else β2) * mB x a ^ 2 =
      β2 * ∑ k ∈ range 4071,
          (pairs2.toList[k]?).elim 0 fun p => (xFree x p.1 * xFree x p.2) ^ 2 := by
    rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [mB, show ¬ (91 + k = 0) by omega, show ¬ (91 + k ≤ 90) by omega, ite_false,
      Nat.add_sub_cancel_left, Array.getElem?_toList]
    rcases pairs2[k]? with _ | ⟨v, w⟩ <;> simp
  rw [e0, e1, e2]
  have d1 := deg1_le x
  have d2 := (sum_range_getElem?_le pairs2.toList (fun p => (xFree x p.1 * xFree x p.2) ^ 2)
    (fun _ => sq_nonneg _) 4071).trans (pairs2_sum_le x)
  have s0 : 0 ≤ ∑ v ∈ range 90, xFree x v ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have d2' : (∑ v ∈ range 90, xFree x v ^ 2) ^ 2 ≤ MB x ^ 2 := pow_le_pow_left₀ s0 d1 2
  nlinarith [mul_le_mul_of_nonneg_left d1 h1, mul_le_mul_of_nonneg_left (d2.trans d2') h2]

end D4Packing.Capture.Files
