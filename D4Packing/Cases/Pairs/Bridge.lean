/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.ChordGen

/-!
# Families and sets of inner and outer points

The two readings of "a set of `N` inner and `m` outer points": a family `y : Fin n → ℝ⁴` (as in
`ThmCases` and `PairBound`) and a finite set `Y` (`InOut`, as in Lemma 6.11).
-/

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

theorem sepset_image {n : ℕ} {y : Fin n → E4} (hsep : Sep 2 y) : SepSet 2 (univ.image y) := by
  intro z hz w hw hzw
  simp only [mem_image, mem_univ, true_and] at hz hw
  obtain ⟨i, rfl⟩ := hz; obtain ⟨j, rfl⟩ := hw
  exact hsep i j (fun h => hzw (by rw [h]))

/-- A family of `n` separated points with `N` inner points gives a set of `N` inner and `n - N`
outer points, with the same sum of `K₁`. -/
theorem inout_of_family {n N : ℕ} (y : Fin n → E4) (hnorm : ∀ i, 2 ≤ ‖y i‖ ∧ ‖y i‖ < ζ)
    (hsep : Sep 2 y)
    (hN : (univ.filter (fun i => ‖y i‖ ≤ ρ)).card = N) :
    InOut N (n - N) (univ.image y) ∧ ∑ z ∈ univ.image y, K1 ‖z‖ = ∑ i, K1 ‖y i‖ := by
  have hinj : Function.Injective y := injective_of_sep (by norm_num) hsep
  refine ⟨⟨?_, sepset_image hsep, ?_, ?_⟩, sum_image (fun a _ b _ h => hinj h)⟩
  · intro z hz; simp only [mem_image, mem_univ, true_and] at hz; obtain ⟨i, rfl⟩ :=
      hz; exact hnorm i
  · rw [filter_image, card_image_of_injective _ hinj, hN]
  · rw [filter_image, card_image_of_injective _ hinj]
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => ‖y i‖ ≤ ρ)
    rw [card_univ, Fintype.card_fin, hN] at this
    have e : univ.filter (fun i : Fin n => ρ < ‖y i‖) =
        univ.filter (fun i : Fin n => ¬ ‖y i‖ ≤ ρ) := by
      ext i; simp only [mem_filter, mem_univ, true_and, not_le]
    rw [e]; omega

/-- A set of `N` inner and `m` outer points, listed with its inner points first. -/
theorem family_of_inout {N m : ℕ} (Y : Finset E4) (hY : InOut N m Y) :
    ∃ y : Fin (N + m) → E4, Sep 2 y ∧ (∀ i : Fin (N + m), i.val < N → 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ ρ) ∧
      (∀ i : Fin (N + m), N ≤ i.val → ρ < ‖y i‖ ∧ ‖y i‖ < ζ) ∧ (∀ i, y i ∈ Y) ∧
      ∑ z ∈ Y, K1 ‖z‖ = ∑ i, K1 ‖y i‖ := by
  obtain ⟨hn, hs, hin, hout⟩ := hY
  set A := Y.filter (fun z => ‖z‖ ≤ ρ) with hA
  set B := Y.filter (fun z => ρ < ‖z‖) with hB
  set eA := Finset.equivFinOfCardEq hin
  set eB := Finset.equivFinOfCardEq hout
  set a : Fin N → E4 := fun i => (eA.symm i : E4) with ha
  set b : Fin m → E4 := fun j => (eB.symm j : E4) with hb
  have haA : ∀ i, a i ∈ A := fun i => (eA.symm i).2
  have hbB : ∀ j, b j ∈ B := fun j => (eB.symm j).2
  have hainj : Function.Injective a := fun i j h => eA.symm.injective (Subtype.ext h)
  have hbinj : Function.Injective b := fun i j h => eB.symm.injective (Subtype.ext h)
  have hab : ∀ i j, a i ≠ b j := by
    intro i j h
    have h1 := (mem_filter.1 (haA i)).2
    have h2 := (mem_filter.1 (hbB j)).2
    rw [h] at h1; linarith
  set y := Fin.append a b with hy
  have hinj : Function.Injective y := Fin.append_injective_iff.2 ⟨hainj, hbinj, hab⟩
  have hmem : ∀ i, y i ∈ Y := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [hy, Fin.append_left]; exact mem_of_mem_filter _ (haA i)
    · rw [hy, Fin.append_right]; exact mem_of_mem_filter _ (hbB j)
  refine ⟨y, fun i j hij => hs _ (hmem i) _ (hmem j) (fun h => hij (hinj h)), ?_, ?_, hmem, ?_⟩
  · intro i hi
    have : i = Fin.castAdd m ⟨i.val, hi⟩ := Fin.ext rfl
    rw [this, hy, Fin.append_left]
    exact ⟨(hn _ (mem_of_mem_filter _ (haA _))).1, (mem_filter.1 (haA _)).2⟩
  · intro i hi
    have : i = Fin.natAdd N ⟨i.val - N, by omega⟩ := Fin.ext (by simp; omega)
    rw [this, hy, Fin.append_right]
    exact ⟨(mem_filter.1 (hbB _)).2, (hn _ (mem_of_mem_filter _ (hbB _))).2⟩
  · rw [Fin.sum_univ_add]
    simp only [hy, Fin.append_left, Fin.append_right]
    have e : Y.filter (fun z => ¬ ‖z‖ ≤ ρ) = B := by
      rw [hB]; ext z; simp only [mem_filter, not_le]
    rw [← sum_filter_add_sum_filter_not Y (fun z => ‖z‖ ≤ ρ), e, ← hA]
    congr 1
    · rw [← sum_coe_sort A, ← Equiv.sum_comp eA.symm]
    · rw [← sum_coe_sort B, ← Equiv.sum_comp eB.symm]

end D4Packing.CasePairs
