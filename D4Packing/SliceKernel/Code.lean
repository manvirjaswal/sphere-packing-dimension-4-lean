/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.SliceKernel.Model

/-!
# The level-two positivity on a finite code

The form in which the proof of Proposition 5.7 (Section D.6) uses the level-two positivity: for a
finite set `𝒞 ⊂ ℝ⁴` and the vector `𝟏` indexed by the subsets of `𝒞` of size at most `2` with all
entries `1`, a kernel `K` given by positive semidefinite blocks satisfies
`0 ≤ ⟨K, 𝟏𝟏ᵗ⟩ = K(∅,∅) + Σ_{S ⊆ 𝒞, 1 ≤ |S| ≤ 4} 𝒜₂K(S)`, where
`𝒜₂K(S) = Σ_{J ∪ J' = S} K(J, J')` ([dLLdMK24, Proposition 2.3]); this is
`prop_slices_vcert_level2`.
-/

namespace D4Packing.SliceKernel
open Finset

noncomputable section

/-- Taking a finite sum out of a kernel sum. -/
theorem sum_out {ι Λ : Type*} (I : Finset ι) (S : Finset Λ) (c : ι → ℝ) (A : Λ → ι → ι → ℝ) :
    ∑ i ∈ I, ∑ i' ∈ I, c i * c i' * ∑ a ∈ S, A a i i'
      = ∑ a ∈ S, ∑ i ∈ I, ∑ i' ∈ I, c i * c i' * A a i i' := by
  calc ∑ i ∈ I, ∑ i' ∈ I, c i * c i' * ∑ a ∈ S, A a i i'
      = ∑ i ∈ I, ∑ i' ∈ I, ∑ a ∈ S, c i * c i' * A a i i' :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => Finset.mul_sum _ _ _
    _ = ∑ i ∈ I, ∑ a ∈ S, ∑ i' ∈ I, c i * c i' * A a i i' :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ a ∈ S, ∑ i ∈ I, ∑ i' ∈ I, c i * c i' * A a i i' := Finset.sum_comm

/-- The kernel `K(J, J') = Σ_{λ ∈ S} ⟨F_λ, Z_λ(J, J')⟩` of [dLLdMK24, p. 4 and §4]: `S` a finite
set of labels, `(l1 a, l2 a)` the signature of the label `a`, `tup a` its family of index tuples and
`F a` its block. -/
def Kern {Λ : Type*} (S : Finset Λ) (l1 l2 : Λ → ℕ) (T : Λ → Type*) [∀ a, Fintype (T a)]
    (tup : ∀ a, T a → Tup) (F : ∀ a, Matrix (T a) (T a) ℝ) (J J' : Sub2) : ℝ :=
  ∑ a ∈ S, ∑ t, ∑ t', F a t t' * Z (l1 a) (l2 a) (tup a t) (tup a t') J J'

/-- A kernel given by positive semidefinite blocks is a positive kernel on the sets of at most two
points of `ℝ⁴` (the positivity of [dLLdMK24, p. 4]). -/
theorem kern_pos {Λ ι : Type*} (S : Finset Λ) (l1 l2 : Λ → ℕ) (T : Λ → Type*) [∀ a, Fintype (T a)]
    (tup : ∀ a, T a → Tup) (F : ∀ a, Matrix (T a) (T a) ℝ) (hF : ∀ a ∈ S, (F a).PosSemidef)
    (I : Finset ι) (J : ι → Sub2) (c : ι → ℝ) :
    0 ≤ ∑ i ∈ I, ∑ i' ∈ I, c i * c i' * Kern S l1 l2 T tup F (J i) (J i') := by
  unfold Kern
  rw [sum_out]
  exact Finset.sum_nonneg fun a ha => level2_psd (l1 a) (l2 a) (tup a) (F a) (hF a ha) I J c

/-! ### A finite code -/

/-- The subsets of size at most 2 of a finite set. -/
def subs2 (C : Finset R4) : Finset (Finset R4) := C.powerset.filter fun J => J.card ≤ 2

/-- The subsets of size at most 4 of a finite set. -/
def subs4 (C : Finset R4) : Finset (Finset R4) := C.powerset.filter fun S => S.card ≤ 4

theorem mem_subs2 {C J : Finset R4} : J ∈ subs2 C ↔ J ⊆ C ∧ J.card ≤ 2 := by
  simp [subs2]

theorem mem_subs4 {C S : Finset R4} : S ∈ subs4 C ↔ S ⊆ C ∧ S.card ≤ 4 := by
  simp [subs4]

/-- A finite set of at most two points with its points listed (a pair in the order of
`Finset.toList`; by `Z_swap_left` and `Z_swap_right` the kernel at admissible tuples does not depend
on that order). Sets of more than two points are sent to `empty`; they are never used. -/
def Sub2.ofFinset (J : Finset R4) : Sub2 :=
  match J.toList with
  | [] => .empty
  | [x] => .single x
  | [x, y] => .pair x y
  | _ => .empty

theorem ofFinset_empty : Sub2.ofFinset ∅ = .empty := by
  simp [Sub2.ofFinset]

/-- `𝒜₂K(S) = Σ_{J, J' of size ≤ 2, J ∪ J' = S} K(J, J')` ([dLLdMK24, p. 4]). -/
def A2 (K : Finset R4 → Finset R4 → ℝ) (S : Finset R4) : ℝ :=
  ∑ J ∈ subs2 S, ∑ J' ∈ subs2 S, if J ∪ J' = S then K J J' else 0

theorem A2_eq (K : Finset R4 → Finset R4 → ℝ) (C S : Finset R4) (hS : S ⊆ C) :
    A2 K S = ∑ J ∈ subs2 C, ∑ J' ∈ subs2 C, if J ∪ J' = S then K J J' else 0 := by
  have hsub : subs2 S ⊆ subs2 C := fun J hJ => by
    rw [mem_subs2] at hJ ⊢
    exact ⟨hJ.1.trans hS, hJ.2⟩
  calc A2 K S
      = ∑ J ∈ subs2 S, ∑ J' ∈ subs2 C, (if J ∪ J' = S then K J J' else 0) := by
        unfold A2
        refine Finset.sum_congr rfl fun J _ =>
          Finset.sum_subset hsub fun J' hJ' hn => ite_eq_right fun h => hn ?_
        rw [mem_subs2] at hJ' ⊢
        refine ⟨?_, hJ'.2⟩
        rw [← h]
        exact Finset.subset_union_right
    _ = ∑ J ∈ subs2 C, ∑ J' ∈ subs2 C, (if J ∪ J' = S then K J J' else 0) := by
        refine Finset.sum_subset hsub fun J hJ hn =>
          Finset.sum_eq_zero fun J' _ => ite_eq_right fun h => hn ?_
        rw [mem_subs2] at hJ ⊢
        refine ⟨?_, hJ.2⟩
        rw [← h]
        exact Finset.subset_union_left

/-- The regrouping by unions: `⟨K, 𝟏𝟏ᵗ⟩ = Σ_{S ⊆ 𝒞, |S| ≤ 4} 𝒜₂K(S)`. -/
theorem sum_subs2_eq_sum_A2 (K : Finset R4 → Finset R4 → ℝ) (C : Finset R4) :
    ∑ J ∈ subs2 C, ∑ J' ∈ subs2 C, K J J' = ∑ S ∈ subs4 C, A2 K S := by
  calc ∑ J ∈ subs2 C, ∑ J' ∈ subs2 C, K J J'
      = ∑ J ∈ subs2 C, ∑ J' ∈ subs2 C, ∑ S ∈ subs4 C, (if J ∪ J' = S then K J J' else 0) := by
        refine Finset.sum_congr rfl fun J hJ => Finset.sum_congr rfl fun J' hJ' => ?_
        rw [Finset.sum_ite_eq, ite_eq_left]
        rw [mem_subs2] at hJ hJ'
        rw [mem_subs4]
        exact ⟨Finset.union_subset hJ.1 hJ'.1, (Finset.card_union_le J J').trans (by omega)⟩
    _ = ∑ J ∈ subs2 C, ∑ S ∈ subs4 C, ∑ J' ∈ subs2 C, (if J ∪ J' = S then K J J' else 0) :=
        Finset.sum_congr rfl fun J _ => Finset.sum_comm
    _ = ∑ S ∈ subs4 C, ∑ J ∈ subs2 C, ∑ J' ∈ subs2 C, (if J ∪ J' = S then K J J' else 0) :=
        Finset.sum_comm
    _ = ∑ S ∈ subs4 C, A2 K S :=
        Finset.sum_congr rfl fun S hS => (A2_eq K C S (mem_subs4.1 hS).1).symm

theorem A2_empty (K : Finset R4 → Finset R4 → ℝ) : A2 K ∅ = K ∅ ∅ := by
  have h : subs2 (∅ : Finset R4) = {∅} := by
    ext J
    rw [mem_subs2]
    constructor
    · intro hJ
      exact Finset.mem_singleton.2 (Finset.subset_empty.1 hJ.1)
    · intro hJ
      rw [Finset.mem_singleton.1 hJ]
      exact ⟨Finset.Subset.refl _, by simp⟩
  unfold A2
  rw [h, Finset.sum_singleton, Finset.sum_singleton, ite_eq_left (Finset.empty_union ∅)]

/-- The level-two positivity in the form of the proof of Proposition 5.7 (Section D.6;
[dLLdMK24, p. 4, §4 and Proposition 2.3]): for a finite set `C` of points of `ℝ⁴` and a kernel `K`
given by positive semidefinite blocks, with `𝟏` the all-ones vector indexed by the subsets of `C` of
size at most `2`, `0 ≤ ⟨K, 𝟏𝟏ᵗ⟩ = K(∅, ∅) + Σ_{S ⊆ C, 1 ≤ |S| ≤ 4} 𝒜₂K(S)`. -/
theorem prop_slices_vcert_level2 {Λ : Type*} (S : Finset Λ) (l1 l2 : Λ → ℕ) (T : Λ → Type*)
    [∀ a, Fintype (T a)] (tup : ∀ a, T a → Tup) (F : ∀ a, Matrix (T a) (T a) ℝ)
    (hF : ∀ a ∈ S, (F a).PosSemidef) (C : Finset R4) :
    0 ≤ ∑ J ∈ subs2 C, ∑ J' ∈ subs2 C,
          Kern S l1 l2 T tup F (Sub2.ofFinset J) (Sub2.ofFinset J')
    ∧ ∑ J ∈ subs2 C, ∑ J' ∈ subs2 C, Kern S l1 l2 T tup F (Sub2.ofFinset J) (Sub2.ofFinset J')
        = Kern S l1 l2 T tup F .empty .empty
          + ∑ Q ∈ (subs4 C).erase ∅,
              A2 (fun J J' => Kern S l1 l2 T tup F (Sub2.ofFinset J) (Sub2.ofFinset J')) Q := by
  constructor
  · have h := kern_pos S l1 l2 T tup F hF (subs2 C) Sub2.ofFinset (fun _ => 1)
    simp only [one_mul] at h
    exact h
  · rw [sum_subs2_eq_sum_A2
      (fun J J' => Kern S l1 l2 T tup F (Sub2.ofFinset J) (Sub2.ofFinset J')) C]
    have hmem : (∅ : Finset R4) ∈ subs4 C := by
      rw [mem_subs4]
      exact ⟨Finset.empty_subset C, by simp⟩
    rw [← Finset.add_sum_erase (subs4 C) _ hmem, A2_empty, ofFinset_empty]

end

end D4Packing.SliceKernel
