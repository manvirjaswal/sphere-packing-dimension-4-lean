/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Bridge.Matching

/-!
# The number of nearly antipodal pairs

For a `(4,24,318/625)` code the nearly antipodal pairs form a matching (Section 5.4), so their
number `m` is at most `12`, and if `m = 12` every point lies in a nearly antipodal pair.
-/

namespace D4Packing.Bridge
open Finset
noncomputable section

/-- The nearly antipodal pairs `(i, j)`, `i < j`. -/
def strongPairs (W : Fin 24 → E4) : Finset (Fin 24 × Fin 24) :=
  Finset.univ.filter fun p : Fin 24 × Fin 24 =>
    p.1 < p.2 ∧ inner ℝ (W p.1) (W p.2) < -(87 / 100 : ℝ)

theorem mStrong_eq (W : Fin 24 → E4) : mStrong W = (strongPairs W).card := rfl

theorem mem_strongPairs {W : Fin 24 → E4} {p : Fin 24 × Fin 24} :
    p ∈ strongPairs W ↔ p.1 < p.2 ∧ Strong W p.1 p.2 := by
  simp [strongPairs, Strong]

/-- The first (`false`) or the second (`true`) point of a pair. -/
def endpt : (Fin 24 × Fin 24) × Bool → Fin 24
  | (p, false) => p.1
  | (p, true) => p.2

theorem endpt_injOn {W : Fin 24 → E4} (hW : IsCode (318 / 625) W) :
    Set.InjOn endpt (↑(strongPairs W ×ˢ (Finset.univ : Finset Bool)) :
        Set ((Fin 24 × Fin 24) × Bool)) := by
  rintro ⟨p, b⟩ hp ⟨q, c⟩ hq h
  have hp' : p.1 < p.2 ∧ Strong W p.1 p.2 := by
    have : p ∈ strongPairs W := by simpa using hp
    exact mem_strongPairs.mp this
  have hq' : q.1 < q.2 ∧ Strong W q.1 q.2 := by
    have : q ∈ strongPairs W := by simpa using hq
    exact mem_strongPairs.mp this
  cases b <;> cases c
  · have h1 : p.1 = q.1 := h
    have h2 : p.2 = q.2 := strong_unique hW hp'.2 (h1 ▸ hq'.2)
    rw [Prod.ext h1 h2]
  · exfalso
    have h1 : p.1 = q.2 := h
    have h2 : p.2 = q.1 := strong_unique hW hp'.2 (h1 ▸ hq'.2.symm)
    have := hp'.1
    have := hq'.1
    rw [h1, h2] at *
    exact lt_asymm ‹q.2 < q.1› ‹q.1 < q.2›
  · exfalso
    have h1 : p.2 = q.1 := h
    have h2 : p.1 = q.2 := strong_unique hW hp'.2.symm (h1 ▸ hq'.2)
    have := hp'.1
    have := hq'.1
    rw [h1, h2] at *
    exact lt_asymm ‹q.2 < q.1› ‹q.1 < q.2›
  · have h1 : p.2 = q.2 := h
    have h2 : p.1 = q.1 := strong_unique hW hp'.2.symm (h1 ▸ hq'.2.symm)
    rw [Prod.ext h2 h1]

/-- `m ≤ 12` (Section 5.4), as the nearly antipodal pairs form a matching. -/
theorem mStrong_le {W : Fin 24 → E4} (hW : IsCode (318 / 625) W) : mStrong W ≤ 12 := by
  have h := Finset.card_le_card_of_injOn endpt (fun _ _ => Finset.mem_univ _) (endpt_injOn hW)
  rw [Finset.card_product] at h
  simp at h
  rw [mStrong_eq]
  omega

/-- If `m = 12`, every point lies in a nearly antipodal pair (the perfect matching of Section D.3).
-/
theorem perfect_of_m12 {W : Fin 24 → E4} (hW : IsCode (318 / 625) W)
    (hm : mStrong W = 12) (i : Fin 24) :
    ∃ j, Strong W i j := by
  classical
  have hcard : ((strongPairs W ×ˢ (Finset.univ : Finset Bool)).image endpt).card = 24 := by
    rw [Finset.card_image_of_injOn (endpt_injOn hW), Finset.card_product, ← mStrong_eq, hm]
    simp
  have huniv : (strongPairs W ×ˢ (Finset.univ : Finset Bool)).image endpt = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hcard]; simp)
  have hi : i ∈ (strongPairs W ×ˢ (Finset.univ : Finset Bool)).image endpt := by
    rw [huniv]; exact Finset.mem_univ i
  obtain ⟨⟨p, b⟩, hp, hpi⟩ := Finset.mem_image.mp hi
  have hp' : p.1 < p.2 ∧ Strong W p.1 p.2 := by
    have : p ∈ strongPairs W := by simpa using hp
    exact mem_strongPairs.mp this
  cases b
  · have : p.1 = i := hpi
    exact ⟨p.2, this ▸ hp'.2⟩
  · have : p.2 = i := hpi
    exact ⟨p.1, this ▸ hp'.2.symm⟩

end

end D4Packing.Bridge
