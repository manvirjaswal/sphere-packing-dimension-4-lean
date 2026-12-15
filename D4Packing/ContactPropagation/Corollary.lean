/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.ContactPropagation.Packing

/-!
# Corollary 1.3

Corollary 1.3 (`cor_contacts`), as in Section 7: the contact displacements at each center, halved,
are a `(4,24,1/2)` code, so by the second statement of Theorem 5.1 they form a frame
(`frame_at_contact`), and `packing_of_frames` concludes. Also the converse
(`contacts_of_packing`). A packing of unit balls is given by its set of centers `X`, at mutual
distances at least `2`.
-/

noncomputable section

namespace D4Packing.ContactPropagation

open D4Packing.PackingBounds D4Packing.Rigidity
open scoped RealInnerProductSpace

/-- **Theorem 5.1**, second statement: every `24` unit vectors of `ℝ⁴` with pairwise inner
products at most `1/2` are, in some order, a rotated copy of `u_1, …, u_24`. (As a proposition,
for points of `E4`, with a linear isometry `S` in place of a rotation and `σ` for the order.) -/
def FrameOfCapHalf : Prop :=
  ∀ W : Fin 24 → E4, (∀ i, ‖W i‖ = 1) →
    (∀ i j, i ≠ j → ⟪W i, W j⟫ ≤ 1 / 2) →
      ∃ S : E4 ≃ₗᵢ[ℝ] E4, ∃ σ : Equiv.Perm (Fin 24),
        ∀ i, W i = S (WithLp.toLp 2 (u (σ i)))

theorem ncard_contacts (X : Set E4) (p : E4) :
    {y ∈ X | dist p y = 2}.ncard = (contacts X p).ncard := by
  have h : Set.BijOn (fun y => y - p) {y ∈ X | dist p y = 2} (contacts X p) := by
    refine ⟨?_, (show Function.Injective (fun y => y - p) from
      fun a b h => by simpa using h).injOn, ?_⟩
    · rintro y ⟨hy, hd⟩
      exact ⟨by simpa using hy, by rw [← dist_eq_norm, dist_comm, hd]⟩
    · rintro v ⟨hv, hd⟩
      exact ⟨p + v, ⟨hv, by rw [dist_comm, dist_eq_norm, add_sub_cancel_left, hd]⟩,
        add_sub_cancel_left _ _⟩
  exact h.ncard_eq

/-- Section 7: at a center with exactly `24` contacts the contact displacements form a frame, since
halved they are a `(4,24,1/2)` code, which `hcap` identifies. -/
theorem frame_at_contact {B : E4 ≃ₗᵢ[ℝ] E4} (hB : B '' shell = Set.range doubled)
    (hcap : FrameOfCapHalf) {X : Set E4}
    (hs : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2 ≤ dist x y)
    {p : E4} (hc : {y ∈ X | dist p y = 2}.ncard = 24) : IsFrame (contacts X p) := by
  rw [ncard_contacts] at hc
  let := (Set.finite_of_ncard_ne_zero (by rw [hc]; decide : (contacts X p).ncard ≠ 0)).fintype
  have hc' : Fintype.card (contacts X p) = 24 := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hc
    exact hc
  let e := (Fintype.equivFinOfCardEq hc').symm
  let V (i : Fin 24) : E4 := e i
  let W (i : Fin 24) := (1 / 2 : ℝ) • V i
  have hv (i) : ‖V i‖ = 2 := (e i).property.2
  have hw (i) : ‖W i‖ = 1 := by
    simp [W, norm_smul, hv]
  have hx (i j) (hij : i ≠ j) : ⟪W i, W j⟫ ≤ 1 / 2 := by
    have hne : p + V i ≠ p + V j :=
      fun h => hij (e.injective (Subtype.ext (add_left_cancel h)))
    have h := hs _ (e i).property.1 _ (e j).property.1 hne
    change 2 ≤ dist (p + V i) (p + V j) at h
    rw [dist_add_left, dist_eq_norm] at h
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h 2
    rw [norm_sub_sq_real, hv, hv] at hsq
    simp only [W, real_inner_smul_left, real_inner_smul_right]
    linarith only [hsq]
  obtain ⟨S, σ, he⟩ := hcap W hw hx
  have hvS (i) : V i = S (doubled (σ i)) := by
    have hu : (2 : ℝ) • WithLp.toLp 2 (u (σ i)) = doubled (σ i) := by
      ext a
      change 2 * ((U2 (σ i) a : ℝ) / 2) = (U2 (σ i) a : ℝ)
      ring
    rw [← hu, map_smul, ← he]
    simp [W, smul_smul]
  refine ⟨B.trans S, ?_⟩
  change contacts X p = (S ∘ B) '' shell
  have him : (S ∘ B) '' shell = S '' (B '' shell) := (Set.image_image S B shell).symm
  rw [him, hB, ← Set.range_comp]
  ext x
  constructor
  · intro h
    obtain ⟨i, hi⟩ := e.surjective ⟨x, h⟩
    exact ⟨σ i, (hvS i).symm.trans (congrArg Subtype.val hi)⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨i, rfl⟩ := σ.surjective j
    change S (doubled (σ i)) ∈ contacts X p
    rw [← hvS]
    exact (e i).property

end D4Packing.ContactPropagation

namespace D4Packing.PackingBounds

open D4Packing.ContactPropagation

/-- **Corollary 1.3.** A nonempty packing of unit balls in `ℝ⁴` in which every ball touches
exactly `24` others is a translate of `S √2 D₄` for some rotation `S` of `ℝ⁴`. (The packing is
its set of centers `X`; a rotation is a linear isometry of determinant `1`; the facts `hspan` and
`hB` about `R_0` and the second statement of Theorem 5.1 (`hcap`) are hypotheses.) -/
theorem cor_contacts (hspan : Submodule.span ℤ shell = D4lat)
    {B : E4 ≃ₗᵢ[ℝ] E4} (hB : B '' shell = Set.range doubled)
    (hcap : FrameOfCapHalf) (X : Set E4) (hne : X.Nonempty)
    (hs : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2 ≤ dist x y)
    (hc : ∀ p ∈ X, {y ∈ X | dist p y = 2}.ncard = 24) :
    ∃ (C : E4) (S : E4 ≃ₗᵢ[ℝ] E4), LinearMap.det S.toLinearEquiv.toLinearMap = 1 ∧
      X = (fun v => C + S v) '' D4set :=
  packing_of_frames hspan hB hne hs (fun p hp => frame_at_contact hB hcap hs (hc p hp))

/-- The converse of Corollary 1.3, for every orthogonal `S`: `C + S √2 D₄` is a nonempty packing in
which every ball touches exactly `24` others. -/
theorem contacts_of_packing (hcard : shell.ncard = 24)
    {X : Set E4} (C : E4) (S : E4 ≃ₗᵢ[ℝ] E4)
    (hX : X = (fun v => C + S v) '' D4set) :
    X.Nonempty ∧ (∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2 ≤ dist x y) ∧
      ∀ p ∈ X, {y ∈ X | dist p y = 2}.ncard = 24 := by
  obtain ⟨hne, hs, hf⟩ := frames_of_packing C S hX
  refine ⟨hne, hs, fun p hp => ?_⟩
  obtain ⟨T, hT⟩ := hf p hp
  rw [ncard_contacts, hT, Set.ncard_image_of_injective _ T.injective, hcard]

end D4Packing.PackingBounds
