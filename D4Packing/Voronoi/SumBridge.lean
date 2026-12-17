/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Voronoi.Small

/-!
# The orders of Theorem 2.4 as reorderings of a family of sites

Theorem 2.4 sums over the `(k + 1)!` orders of a set of sites by deleting sites one at a time
(`orderSum`, with the squared circumradius `sOf` of each subfamily). Here an order is a family
`x ∘ σ`, and its numbers are `sI (x ∘ σ) i`, the squared circumradii of its initial sets. For a
family of sites on a small sphere, Lemma 2.2 (the hypothesis `LemSites`) gives
`sOf u = cr2 (range u)` for every subfamily `u` that `orderSum` uses, and `orderSum x Φ` is the sum
of `2 Φ(sI (x ∘ τ t) 1, …, sI (x ∘ τ t) 4)` over an index set of `t`, with one permutation `τ t`
for each deletion sequence (`exists_perm_family`).
-/

namespace D4Packing.Voronoi

open Set Metric Real D4Packing.CellBounds Equiv D4Packing.PackingBounds

noncomputable section

/-- For a family of sites on a small sphere, `sOf` is the squared circumradius of its set, by
Lemma 2.2. -/
theorem sOf_eq_cr2 (hsites : LemSites) {ι : Type} [Fintype ι] [DecidableEq ι] {X : Set E4}
    {v : ι → E4}
    (hS : SmallSet X v) : sOf v = cr2 (range v) := by
  obtain ⟨o, r, hr, hd⟩ := hS.small
  obtain ⟨-, ⟨hind, -⟩, -⟩ := hsites ι X v hS.packing hS.inj hS.mem hS.card2 o r hr hd
  have h2 := hS.card2
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
  have hG : Good X (range v) :=
    good_of_sphere hsites hS.packing (by rintro _ ⟨i, rfl⟩; exact hS.mem i) (finite_range v)
      ⟨a, rfl⟩ ⟨b, rfl⟩ (fun h => hab (hS.inj h)) hr (by rintro _ ⟨i, rfl⟩; exact hd i)
  have hF : Face v (cc (range v)) (cr2 (range v)) :=
    ⟨fun i j hij => hS.packing _ (hS.mem i) _ (hS.mem j) (fun h => hij (hS.inj h)), hind,
      hG.circ.1, fun i => hG.circ.2 _ ⟨i, rfl⟩, hG.lt2⟩
  obtain ⟨q', hq'⟩ := sOf_spec ⟨_, _, hF⟩
  exact face_s_unique hq' hF

theorem card_del {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) :
    Fintype.card {j // j ≠ i} = Fintype.card ι - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-- Deleting a site of a small family of at least three sites leaves a small family. -/
theorem _root_.D4Packing.CellBounds.SmallSet.delete {ι : Type} [Fintype ι] [DecidableEq
    ι] {X : Set E4} {v : ι → E4}
    (hS : SmallSet X v) (h3 : 3 ≤ Fintype.card ι) (i : ι) : SmallSet X (D4Packing.CellBounds.del v
        i) := by
  obtain ⟨o, r, hr, hd⟩ := hS.small
  have hc := card_del i
  have h5 := hS.card5
  exact { packing := hS.packing
          inj := fun a b h => Subtype.ext (hS.inj h)
          mem := fun j => hS.mem j
          card2 := by rw [hc]; omega
          card5 := by rw [hc]; omega
          small := ⟨o, r, hr, fun j => hd j⟩ }

theorem range_del1 {ι : Type} [DecidableEq ι] (v : ι → E4) (i : ι) :
    range (D4Packing.CellBounds.del v i) = v '' {c | c ≠ i} := by
  ext y
  constructor
  · rintro ⟨⟨c, hc⟩, rfl⟩
    exact ⟨c, hc, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨c, hc⟩, rfl⟩

theorem range_del2 {ι : Type} [DecidableEq ι] (v : ι → E4) (i : ι) (j : {j // j ≠ i}) :
    range (D4Packing.CellBounds.del (D4Packing.CellBounds.del v i)
        j) = v '' {c | c ≠ i ∧ c ≠ j.1} := by
  ext y
  constructor
  · rintro ⟨⟨⟨c, hc⟩, hcj⟩, rfl⟩
    exact ⟨c, ⟨hc, fun h => hcj (Subtype.ext h)⟩, rfl⟩
  · rintro ⟨c, ⟨hc, hcj⟩, rfl⟩
    exact ⟨⟨⟨c, hc⟩, fun h => hcj (congrArg Subtype.val h)⟩, rfl⟩

theorem range_del3 {ι : Type} [DecidableEq ι] (v : ι → E4) (i : ι) (j : {j // j ≠ i})
    (l : {l : {j // j ≠ i} // l ≠ j}) :
    range (D4Packing.CellBounds.del (D4Packing.CellBounds.del (D4Packing.CellBounds.del v i) j)
        l) = v '' {c | c ≠ i ∧ c ≠ j.1 ∧ c ≠ l.1.1} := by
  ext y
  constructor
  · rintro ⟨⟨⟨⟨c, hc⟩, hcj⟩, hcl⟩, rfl⟩
    exact ⟨c, ⟨hc, fun h => hcj (Subtype.ext h), fun h => hcl (Subtype.ext (Subtype.ext h))⟩, rfl⟩
  · rintro ⟨c, ⟨hc, hcj, hcl⟩, rfl⟩
    exact ⟨⟨⟨⟨c, hc⟩, fun h => hcj (congrArg Subtype.val h)⟩,
      fun h => hcl (congrArg (fun z => z.1.1) h)⟩, rfl⟩

/-- The initial set of `x ∘ σ` of length `m + 1` is the image under `x` of `σ` of the first `m + 1`
positions. -/
theorem pre_comp_perm {k : ℕ} (x : Fin (k + 1) → E4) (σ : Perm (Fin (k + 1))) (m : ℕ)
    (S : Set (Fin (k + 1))) (hS : ∀ n, σ n ∈ S ↔ (n : ℕ) ≤ m) : pre (x ∘ σ) m = x '' S := by
  ext y
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨σ n, (hS n).2 hn, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨σ.symm c, (hS _).1 (by rw [apply_symm_apply]; exact hc), ?_⟩
    simp

/-! ### Permutations with prescribed values at the last positions -/

/-- The transposition of `c` and `σ⁻¹ l` followed by `σ`: it sends `c` to `l`. -/
def pstep {n : ℕ} (σ : Perm (Fin n)) (c l : Fin n) : Perm (Fin n) := σ * swap c (σ.symm l)

theorem pstep_c {n : ℕ} (σ : Perm (Fin n)) (c l : Fin n) : pstep σ c l c = l := by
  simp [pstep, Perm.mul_apply, swap_apply_left]

theorem pstep_a {n : ℕ} (σ : Perm (Fin n)) {c l a : Fin n} (hac : a ≠ c) (hal : σ a ≠ l) :
    pstep σ c l a = σ a := by
  simp only [pstep, Perm.mul_apply]
  rw [swap_apply_of_ne_of_ne hac (fun h => hal (by rw [h, apply_symm_apply]))]

/-- A permutation of `Fin 3` with `2 ↦ i`: the order `x ∘ perm3 i` ends with `x i`. -/
def perm3 (i : Fin 3) : Perm (Fin 3) := pstep 1 2 i

/-- A permutation of `Fin 4` with `3 ↦ i` and, for `j ≠ i`, `2 ↦ j`: the order `x ∘ perm4 i j`
ends with `x j, x i`. -/
def perm4 (i j : Fin 4) : Perm (Fin 4) := pstep (pstep 1 3 i) 2 j

/-- A permutation of `Fin 5` with `4 ↦ i` and, for distinct `i, j, l`, `3 ↦ j` and `2 ↦ l`: the
order `x ∘ perm5 i j l` ends with `x l, x j, x i`. -/
def perm5 (i j l : Fin 5) : Perm (Fin 5) := pstep (pstep (pstep 1 4 i) 3 j) 2 l

theorem perm3_two (i : Fin 3) : perm3 i 2 = i := pstep_c _ _ _

theorem perm4_vals {i j : Fin 4} (hij : j ≠ i) : perm4 i j 3 = i ∧ perm4 i j 2 = j := by
  refine ⟨?_, pstep_c _ _ _⟩
  unfold perm4
  rw [pstep_a _ (by decide) (by rw [pstep_c]; exact Ne.symm hij), pstep_c]

theorem perm5_vals {i j l : Fin 5} (hij : j ≠ i) (hil : l ≠ i) (hjl : l ≠ j) :
    perm5 i j l 4 = i ∧ perm5 i j l 3 = j ∧ perm5 i j l 2 = l := by
  have e4 : pstep (pstep 1 4 i) 3 j 4 = i := by
    rw [pstep_a _ (by decide) (by rw [pstep_c]; exact Ne.symm hij), pstep_c]
  have e3 : pstep (pstep 1 4 i) 3 j 3 = j := pstep_c _ _ _
  refine ⟨?_, ?_, pstep_c _ _ _⟩
  · unfold perm5
    rw [pstep_a _ (by decide) (by rw [e4]; exact Ne.symm hil), e4]
  · unfold perm5
    rw [pstep_a _ (by decide) (by rw [e3]; exact Ne.symm hjl), e3]

/-! ### The numbers `sI` of the orders `x ∘ σ` -/

theorem sI_comp_two (x : Fin (1 + 1) → E4) :
    sI x 1 = cr2 (range x) ∧ sI x 2 = 2 ∧ sI x 3 = 2 ∧ sI x 4 = 2 := by
  refine ⟨?_, by simp [sI], by simp [sI], by simp [sI]⟩
  simp only [sI, le_refl, ↓reduceIte, pre_of_le (x := x) (le_refl 1)]

theorem sI_comp_three (x : Fin (2 + 1) → E4) (σ : Perm (Fin 3)) {i : Fin 3} (h2 : σ 2 = i) :
    sI (x ∘ σ) 1 = cr2 (x '' {c | c ≠ i}) ∧ sI (x ∘ σ) 2 = cr2 (range x) ∧
      sI (x ∘ σ) 3 = 2 ∧ sI (x ∘ σ) 4 = 2 := by
  subst h2
  refine ⟨?_, ?_, by simp [sI], by simp [sI]⟩
  · have hS : ∀ n, σ n ∈ {c | c ≠ σ 2} ↔ (n : ℕ) ≤ 1 := by
      intro n
      simp only [mem_ofPred_eq, σ.injective.ne_iff]
      revert n; decide
    simp only [sI, show (1 : ℕ) ≤ 2 by norm_num, ↓reduceIte, pre_comp_perm x σ 1 _ hS]
  · have hS : ∀ n, σ n ∈ (univ : Set (Fin 3)) ↔ (n : ℕ) ≤ 2 := by
      intro n
      simp only [mem_univ, true_iff]
      exact Nat.le_of_lt_succ n.isLt
    simp only [sI, le_refl, ↓reduceIte, pre_comp_perm x σ 2 _ hS, image_univ]

theorem sI_comp_four (x : Fin (3 + 1) → E4) (σ : Perm (Fin 4)) {i j : Fin 4} (h3 : σ 3 = i)
    (h2 : σ 2 = j) :
    sI (x ∘ σ) 1 = cr2 (x '' {c | c ≠ i ∧ c ≠ j}) ∧ sI (x ∘ σ) 2 = cr2 (x '' {c | c ≠ i}) ∧
      sI (x ∘ σ) 3 = cr2 (range x) ∧ sI (x ∘ σ) 4 = 2 := by
  subst h3 h2
  refine ⟨?_, ?_, ?_, by simp [sI]⟩
  · have hS : ∀ n, σ n ∈ {c | c ≠ σ 3 ∧ c ≠ σ 2} ↔ (n : ℕ) ≤ 1 := by
      intro n
      simp only [mem_ofPred_eq, σ.injective.ne_iff]
      revert n; decide
    simp only [sI, show (1 : ℕ) ≤ 3 by norm_num, ↓reduceIte, pre_comp_perm x σ 1 _ hS]
  · have hS : ∀ n, σ n ∈ {c | c ≠ σ 3} ↔ (n : ℕ) ≤ 2 := by
      intro n
      simp only [mem_ofPred_eq, σ.injective.ne_iff]
      revert n; decide
    simp only [sI, show (2 : ℕ) ≤ 3 by norm_num, ↓reduceIte, pre_comp_perm x σ 2 _ hS]
  · have hS : ∀ n, σ n ∈ (univ : Set (Fin 4)) ↔ (n : ℕ) ≤ 3 := by
      intro n
      simp only [mem_univ, true_iff]
      exact Nat.le_of_lt_succ n.isLt
    simp only [sI, le_refl, ↓reduceIte, pre_comp_perm x σ 3 _ hS, image_univ]

theorem sI_comp_five (x : Fin (4 + 1) → E4) (σ : Perm (Fin 5)) {i j l : Fin 5} (h4 : σ 4 = i)
    (h3 : σ 3 = j) (h2 : σ 2 = l) :
    sI (x ∘ σ) 1 = cr2 (x '' {c | c ≠ i ∧ c ≠ j ∧ c ≠ l}) ∧
      sI (x ∘ σ) 2 = cr2 (x '' {c | c ≠ i ∧ c ≠ j}) ∧ sI (x ∘ σ) 3 = cr2 (x '' {c | c ≠ i}) ∧
      sI (x ∘ σ) 4 = cr2 (range x) := by
  subst h4 h3 h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hS : ∀ n, σ n ∈ {c | c ≠ σ 4 ∧ c ≠ σ 3 ∧ c ≠ σ 2} ↔ (n : ℕ) ≤ 1 := by
      intro n
      simp only [mem_ofPred_eq, σ.injective.ne_iff]
      revert n; decide
    simp only [sI, show (1 : ℕ) ≤ 4 by norm_num, ↓reduceIte, pre_comp_perm x σ 1 _ hS]
  · have hS : ∀ n, σ n ∈ {c | c ≠ σ 4 ∧ c ≠ σ 3} ↔ (n : ℕ) ≤ 2 := by
      intro n
      simp only [mem_ofPred_eq, σ.injective.ne_iff]
      revert n; decide
    simp only [sI, show (2 : ℕ) ≤ 4 by norm_num, ↓reduceIte, pre_comp_perm x σ 2 _ hS]
  · have hS : ∀ n, σ n ∈ {c | c ≠ σ 4} ↔ (n : ℕ) ≤ 3 := by
      intro n
      simp only [mem_ofPred_eq, σ.injective.ne_iff]
      revert n; decide
    simp only [sI, show (3 : ℕ) ≤ 4 by norm_num, ↓reduceIte, pre_comp_perm x σ 3 _ hS]
  · have hS : ∀ n, σ n ∈ (univ : Set (Fin 5)) ↔ (n : ℕ) ≤ 4 := by
      intro n
      simp only [mem_univ, true_iff]
      exact Nat.le_of_lt_succ n.isLt
    simp only [sI, le_refl, ↓reduceIte, pre_comp_perm x σ 4 _ hS, image_univ]

/-! ### `orderSum` as a sum over permutations, one for each deletion sequence -/

theorem orderSum_two (hsites : LemSites) {X : Set E4} {x : Fin (1 + 1) → E4} (hS : SmallSet X x)
    (Φ : ℝ → ℝ → ℝ → ℝ → ℝ) :
    orderSum x Φ = ∑ _t : Unit, 2 * Φ (sI (x ∘ (1 : Perm (Fin 2))) 1) (sI (x ∘ (1 : Perm (Fin 2)))
        2)
      (sI (x ∘ (1 : Perm (Fin 2))) 3) (sI (x ∘ (1 : Perm (Fin 2))) 4) := by
  have e : x ∘ (1 : Perm (Fin 2)) = x := by ext1 i; rfl
  obtain ⟨h1, h2, h3, h4⟩ := sI_comp_two x
  rw [e, h1, h2, h3, h4, orderSum, ite_eq_left (by simp), sOf_eq_cr2 hsites hS]
  simp

theorem orderSum_three (hsites : LemSites) {X : Set E4} {x : Fin (2 + 1) → E4} (hS : SmallSet X x)
    (Φ : ℝ → ℝ → ℝ → ℝ → ℝ) :
    orderSum x Φ = ∑ i : Fin 3, 2 * Φ (sI (x ∘ perm3 i) 1) (sI (x ∘ perm3 i) 2)
      (sI (x ∘ perm3 i) 3) (sI (x ∘ perm3 i) 4) := by
  have h3 : 3 ≤ Fintype.card (Fin (2 + 1)) := by simp
  rw [orderSum, ite_eq_right (by simp), ite_eq_left (by simp)]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨e1, e2, e3, e4⟩ := sI_comp_three x (perm3 i) (perm3_two i)
  rw [e1, e2, e3, e4, sOf_eq_cr2 hsites (hS.delete h3 i), sOf_eq_cr2 hsites hS, range_del1]

theorem orderSum_four (hsites : LemSites) {X : Set E4} {x : Fin (3 + 1) → E4} (hS : SmallSet X x)
    (Φ : ℝ → ℝ → ℝ → ℝ → ℝ) :
    orderSum x Φ = ∑ i : Fin 4, ∑ j : {j : Fin 4 // j ≠ i}, 2 * Φ (sI (x ∘ perm4 i j) 1)
      (sI (x ∘ perm4 i j) 2) (sI (x ∘ perm4 i j) 3) (sI (x ∘ perm4 i j) 4) := by
  have h4 : 3 ≤ Fintype.card (Fin (3 + 1)) := by simp
  rw [orderSum, ite_eq_right (by simp), ite_eq_right (by simp), ite_eq_left (by simp)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h3 : 3 ≤ Fintype.card {c : Fin (3 + 1) // c ≠ i} := by rw [card_del]; simp
  obtain ⟨v3, v2⟩ := perm4_vals j.2
  obtain ⟨e1, e2, e3, e4⟩ := sI_comp_four x (perm4 i j) v3 v2
  rw [e1, e2, e3, e4, sOf_eq_cr2 hsites ((hS.delete h4 i).delete h3 j),
      sOf_eq_cr2 hsites (hS.delete h4 i),
    sOf_eq_cr2 hsites hS, range_del2, range_del1]

theorem orderSum_five (hsites : LemSites) {X : Set E4} {x : Fin (4 + 1) → E4} (hS : SmallSet X x)
    (Φ : ℝ → ℝ → ℝ → ℝ → ℝ) :
    orderSum x Φ =
      ∑ i : Fin 5, ∑ j : {j : Fin 5 // j ≠ i}, ∑ l : {l : {j : Fin 5 // j ≠ i} // l ≠ j},
        2 * Φ (sI (x ∘ perm5 i j l.1) 1) (sI (x ∘ perm5 i j l.1) 2) (sI (x ∘ perm5 i j l.1) 3)
          (sI (x ∘ perm5 i j l.1) 4) := by
  have h5 : 3 ≤ Fintype.card (Fin (4 + 1)) := by simp
  rw [orderSum, ite_eq_right (by simp), ite_eq_right (by simp), ite_eq_right (by simp)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_
  have h4 : 3 ≤ Fintype.card {c : Fin (4 + 1) // c ≠ i} := by rw [card_del]; simp
  have h3 : 3 ≤ Fintype.card {c : {c : Fin (4 + 1) // c ≠ i} // c ≠ j} := by
    rw [card_del, card_del]; simp
  have hjl : l.1.1 ≠ j.1 := fun h => l.2 (Subtype.ext h)
  obtain ⟨v4, v3, v2⟩ := perm5_vals j.2 l.1.2 hjl
  obtain ⟨e1, e2, e3, e4⟩ := sI_comp_five x (perm5 i j l.1) v4 v3 v2
  rw [e1, e2, e3, e4, sOf_eq_cr2 hsites (((hS.delete h5 i).delete h4 j).delete h3 l),
    sOf_eq_cr2 hsites ((hS.delete h5 i).delete h4 j), sOf_eq_cr2 hsites (hS.delete h5 i),
        sOf_eq_cr2 hsites hS,
    range_del3, range_del2, range_del1]

/-- For `1 ≤ k ≤ 4` there are a nonempty finite index set and one permutation `τ t` for each index
`t` such that, for every family `x` of `k + 1` sites on a small sphere and every `Φ`, `orderSum x Φ`
is the sum over the indices `t` of `2 Φ(sI (x ∘ τ t) 1, …, sI (x ∘ τ t) 4)`. -/
theorem exists_perm_family (hsites : LemSites) {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    ∃ (ι' : Type) (_ : Fintype ι') (_ : Nonempty ι') (τ : ι' → Perm (Fin (k + 1))),
      ∀ (X : Set E4) (x : Fin (k + 1) → E4), SmallSet X x → ∀ Φ : ℝ → ℝ → ℝ → ℝ → ℝ,
        orderSum x Φ = ∑ t, 2 * Φ (sI (x ∘ τ t) 1) (sI (x ∘ τ t) 2) (sI (x ∘ τ t) 3)
          (sI (x ∘ τ t) 4) := by
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl
  · exact ⟨Unit, inferInstance, inferInstance, fun _ => 1, fun X x hS Φ => orderSum_two hsites hS Φ⟩
  · exact ⟨Fin 3, inferInstance, inferInstance, perm3, fun X x hS Φ => orderSum_three hsites hS Φ⟩
  · refine ⟨Σ i : Fin 4, {j : Fin 4 // j ≠ i}, inferInstance, ⟨⟨0, ⟨1, by decide⟩⟩⟩,
      fun t => perm4 t.1 t.2, fun X x hS Φ => ?_⟩
    rw [orderSum_four hsites hS Φ, Fintype.sum_sigma]
  · refine ⟨Σ i : Fin 5, Σ j : {j : Fin 5 // j ≠ i}, {l : {j : Fin 5 // j ≠ i} // l ≠ j},
      inferInstance, ⟨⟨0, ⟨1, by decide⟩, ⟨⟨2, by decide⟩, by decide⟩⟩⟩,
      fun t => perm5 t.1 t.2.1 t.2.2.1, fun X x hS Φ => ?_⟩
    rw [orderSum_five hsites hS Φ, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_sigma]

end

end D4Packing.Voronoi
