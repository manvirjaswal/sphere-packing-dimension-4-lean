/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.ContactPropagation.Geometry
import D4Packing.ContactPropagation.Propagation

/-!
# From frames to the packing

The end of the proof of Corollary 1.3: if the contact displacements at every center of a nonempty
packing form a frame, the centers are `C + S √2 D₄` with `S` a rotation (`packing_of_frames`).
Conversely, for every orthogonal `S` the set `C + S √2 D₄` is a nonempty packing whose contact
displacements at every center form a frame (`frames_of_packing`). Packings are sets of centers at
mutual distances at least `2`.
-/

noncomputable section

namespace D4Packing.ContactPropagation

open D4Packing.PackingBounds Real

/-- The subgroup of the vectors `v` such that translation by `T v` maps `A` onto itself. -/
private def periods (A : Set E4) (T : E4 ≃ₗᵢ[ℝ] E4) : AddSubgroup E4 where
  carrier := {v | ∀ z, z ∈ A ↔ z + T v ∈ A}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw z
    rw [map_add, ← add_assoc]
    exact (hv z).trans (hw _)
  neg_mem' := by
    intro v hv z
    simpa using (hv (z + T (-v))).symm

/-- The induction of the proof of Corollary 1.3: every `C + ℓ` with `ℓ ∈ Λ_C` is a center, since
walks along contacts stay among the centers whose contact displacements are those of `C`. -/
private theorem walk (hspan : Submodule.span ℤ shell = D4lat)
    {B : E4 ≃ₗᵢ[ℝ] E4} (hB : B '' shell = Set.range doubled)
    {X : Set E4} (hf : ∀ x ∈ X, IsFrame (contacts X x))
    {C : E4} (hC : C ∈ X) {T : E4 ≃ₗᵢ[ℝ] E4} (hT : contacts X C = T '' shell) :
    (fun v => C + T v) '' D4set ⊆ X := by
  let A := {x ∈ X | contacts X x = contacts X C}
  have step {x r : E4} (hx : x ∈ A) (hr : r ∈ contacts X C) : x + r ∈ A := by
    have hr' : r ∈ contacts X x := hx.2.symm ▸ hr
    have hy := hr'.1
    have hd : dist x (x + r) = 2 := by
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left, hr'.2]
    exact ⟨hy, (propagate hB hx.1 hy hd (hf x hx.1) (hf _ hy)).symm.trans hx.2⟩
  have inc : D4lat ≤ (periods A T).toIntSubmodule := by
    rw [← hspan]
    apply Submodule.span_le.mpr
    intro v hv
    have hr : T v ∈ contacts X C := hT.symm ▸ Set.mem_image_of_mem T hv
    intro z
    refine ⟨fun hz => step hz hr, fun hz => ?_⟩
    simpa using step hz ((hf C hC).neg hr)
  rintro _ ⟨v, hv, rfl⟩
  rw [D4set_eq] at hv
  have hp : ∀ z, z ∈ A ↔ z + T v ∈ A := inc hv
  exact ((hp C).mp ⟨hC, rfl⟩).1

/-- The last step of the proof of Corollary 1.3: every point is within `√2 < 2` of `C + Λ`, so a
packing that contains `C + Λ` equals it. -/
private theorem exhaust {X : Set E4}
    (hs : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2 ≤ dist x y)
    (C : E4) (S : E4 ≃ₗᵢ[ℝ] E4) (hi : (fun v => C + S v) '' D4set ⊆ X) :
    X = (fun v => C + S v) '' D4set := by
  refine Set.Subset.antisymm (fun x hx => ?_) hi
  obtain ⟨v, hv, hd⟩ := d4_cover (S.symm (x - C))
  have hdist : dist x (C + S v) ≤ √2 := by
    rw [← S.dist_map, S.apply_symm_apply, dist_eq_norm] at hd
    rwa [dist_eq_norm, ← sub_sub]
  refine ⟨v, hv, ?_⟩
  by_contra hne
  have hlt : √2 < 2 := by norm_num
  exact (not_le.mpr (hdist.trans_lt hlt)) (hs x hx _ (hi ⟨v, hv, rfl⟩) (Ne.symm hne))

end D4Packing.ContactPropagation

namespace D4Packing.PackingBounds

open D4Packing.ContactPropagation

/-- The proof of Corollary 1.3 from the frames: a nonempty packing in which the contact
displacements at every center form a frame is `C + S √2 D₄` with `S` a rotation. (`hspan`, that
`R_0` spans `√2 D₄` over `ℤ`, and `hB`, an isometry carrying `R_0` to the doubled roots, are
facts about `R_0` taken as hypotheses.) -/
theorem packing_of_frames (hspan : Submodule.span ℤ shell = D4lat)
    {B : E4 ≃ₗᵢ[ℝ] E4} (hB : B '' shell = Set.range doubled)
    {X : Set E4} (hne : X.Nonempty)
    (hs : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2 ≤ dist x y)
    (hf : ∀ x ∈ X, IsFrame (contacts X x)) :
    ∃ (C : E4) (S : E4 ≃ₗᵢ[ℝ] E4), LinearMap.det S.toLinearEquiv.toLinearMap = 1 ∧
      X = (fun v => C + S v) '' D4set := by
  obtain ⟨C, hC⟩ := hne
  obtain ⟨T, hT⟩ := hf C hC
  obtain ⟨S, hdet, heq⟩ := orient T
  refine ⟨C, S, hdet, exhaust hs C S ?_⟩
  have hi := walk hspan hB hf hC hT
  have h : (fun w => C + w) '' (S '' D4set) ⊆ X := by
    rw [← heq, Set.image_image]
    exact hi
  rw [Set.image_image] at h
  exact h

/-- In `C + S √2 D₄` the contact displacements at every center are `S R_0`. -/
theorem contacts_of_translate (C : E4) (S : E4 ≃ₗᵢ[ℝ] E4)
    {x : E4} (hx : x ∈ (fun v => C + S v) '' D4set) :
    contacts ((fun v => C + S v) '' D4set) x = S '' shell := by
  obtain ⟨v, hv, rfl⟩ := hx
  rw [D4set_eq] at hv
  ext r
  constructor
  · rintro ⟨⟨w, hw, he⟩, hr⟩
    rw [D4set_eq] at hw
    have he' : S (w - v) = r := by
      rw [map_sub, sub_eq_iff_eq_add']
      exact add_left_cancel (a := C) (by rw [← add_assoc]; exact he)
    refine ⟨w - v, ⟨?_, ?_⟩, he'⟩
    · rw [D4set_eq]
      exact D4lat.sub_mem hw hv
    · rw [← S.norm_map, he', hr]
  · rintro ⟨w, ⟨hw, hr⟩, rfl⟩
    rw [D4set_eq] at hw
    refine ⟨⟨v + w, ?_, ?_⟩, (S.norm_map _).trans hr⟩
    · rw [D4set_eq]
      exact D4lat.add_mem hv hw
    · simp [map_add, add_assoc]

/-- The converse of `packing_of_frames`, for every orthogonal `S`: `C + S √2 D₄` is a nonempty
packing whose contact displacements at every center form a frame. -/
theorem frames_of_packing {X : Set E4} (C : E4) (S : E4 ≃ₗᵢ[ℝ] E4)
    (hX : X = (fun v => C + S v) '' D4set) :
    X.Nonempty ∧ (∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2 ≤ dist x y) ∧
      ∀ x ∈ X, IsFrame (contacts X x) := by
  subst X
  refine ⟨?_, ?_, fun x hx => ⟨S, contacts_of_translate C S hx⟩⟩
  · exact ⟨_, 0, by rw [D4set_eq]; exact D4lat.zero_mem, rfl⟩
  · rw [D4set_eq]
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ hne
    rw [dist_add_left, S.dist_map]
    exact D4lat_sep v hv w hw fun h => hne (by rw [h])

end D4Packing.PackingBounds
