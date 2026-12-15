/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Counts.Equality
import D4Packing.Density.PeriodicSets

/-!
# Twenty-four contacts at a center of full weight

For a set `X` with mutual distances at least `2` and a point `p ∈ X` with `W_X(p) = 24`, exactly
`24` points of `X` are at distance `2` from `p`, and every other point is at distance at least `ζ`:
the equality case of Theorem 1.4 for the displacements `y − p`. Used in Section 7.
-/

namespace D4Packing.PackingBounds

/-- `W_X(p)` is the sum of `K₁(|v|)` over the displacements `v = y − p`, `y ∈ X ∖ {p}`. -/
theorem Wcount_eq_displacement_sum (X : Set E4) (p : E4) :
    Wcount X p = ∑' v : ((fun y => y - p) '' (X \ {p}) : Set E4), K1 ‖(v : E4)‖ := by
  let f : E4 → E4 := fun y => y - p
  have hf : Function.Injective f := fun a b h => by simpa [f] using h
  let e := Equiv.Set.image f (X \ {p}) hf
  change Wcount X p = ∑' v : (f '' (X \ {p})), K1 ‖(v : E4)‖
  rw [Wcount, ← e.tsum_eq]
  apply tsum_congr
  intro y
  rw [dist_comm, dist_eq_norm]
  rfl

/-- The translation by `−p` maps the points of `X` at distance `2` from `p` onto the displacements
of norm `2`. -/
theorem contact_displacement_bijOn (X : Set E4) (p : E4) :
    Set.BijOn (fun y => y - p) {y ∈ X | dist p y = 2}
      {v ∈ (fun y => y - p) '' (X \ {p}) | ‖v‖ = 2} := by
  refine ⟨?_, (show Function.Injective (fun y => y - p) from
    fun a b h => by simpa using h).injOn, ?_⟩
  · rintro y ⟨hy, hd⟩
    have hne : y ≠ p := by
      rintro rfl
      norm_num at hd
    exact ⟨⟨y, ⟨hy, hne⟩, rfl⟩, by rw [← dist_eq_norm, dist_comm]; exact hd⟩
  · rintro _ ⟨⟨y, ⟨hy, _⟩, rfl⟩, hd⟩
    exact ⟨y, ⟨hy, by rw [dist_comm, dist_eq_norm]; exact hd⟩, rfl⟩

/-- If `W_X(p) = 24`, exactly `24` points of `X` are at distance `2` from `p`, and every other point
of `X` other than `p` is at distance at least `ζ` from `p`. -/
theorem Wcount_eq_24_rigid (hnear : PropNear) (hmixed : PropMixed)
    (h33 : Prop33) (hcases : ThmCases) {X : Set E4}
    (hs : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2 ≤ dist x y) {p : E4} (hp : p ∈ X)
    (hw : Wcount X p = 24) :
    {y ∈ X | dist p y = 2}.ncard = 24 ∧
      ∀ y ∈ X, y ≠ p → dist p y ≠ 2 → ζ ≤ dist p y := by
  let Y := (fun y => y - p) '' (X \ {p})
  have hr : ∀ v ∈ Y, 2 ≤ ‖v‖ := by
    rintro _ ⟨y, ⟨hy, hne⟩, rfl⟩
    rw [← dist_eq_norm]
    exact hs y hy p hp hne
  have hsep : ∀ v ∈ Y, ∀ w ∈ Y, v ≠ w → 2 ≤ dist v w := by
    rintro _ ⟨x, ⟨hx, _⟩, rfl⟩ _ ⟨y, ⟨hy, _⟩, rfl⟩ hne
    rw [dist_sub_right]
    exact hs x hx y hy (fun h => hne (by rw [h]))
  rw [Wcount_eq_displacement_sum] at hw
  obtain ⟨hc, hgap⟩ := count_ge_24_rigid hnear hmixed h33 hcases Y hr hsep hw.ge
  refine ⟨(contact_displacement_bijOn X p).ncard_eq.trans hc, ?_⟩
  intro y hy hne hd
  rw [dist_comm, dist_eq_norm] at hd ⊢
  exact hgap (y - p) ⟨y, ⟨hy, hne⟩, rfl⟩ hd

/-- If `W_X(p) = 24`, exactly `24` points of `X` are at distance `2` from `p` (the step used in
Section 7). -/
theorem Wcount_eq_24_contacts (hnear : PropNear) (hmixed : PropMixed)
    (h33 : Prop33) (hcases : ThmCases) {X : Set E4}
    (hs : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2 ≤ dist x y) {p : E4} (hp : p ∈ X)
    (hw : Wcount X p = 24) : {y ∈ X | dist p y = 2}.ncard = 24 :=
  (Wcount_eq_24_rigid hnear hmixed h33 hcases hs hp hw).1

end D4Packing.PackingBounds
