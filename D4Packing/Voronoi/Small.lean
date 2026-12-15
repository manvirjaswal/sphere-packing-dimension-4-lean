/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Voronoi.FlagDefs

/-!
# Sets of sites on a small sphere, along an order

What Lemma 2.2, taken as the hypothesis `LemSites`, gives for the initial sets `{x₀, …, x_i}` of
an order of sites lying on a sphere of radius less than `√2` (a `Chain`): each has a circumcenter
in its affine span, squared circumradius less than `2`, and every other site strictly farther from
the circumcenter (`Good`, parts (c) and (e) of Lemma 2.2); and an order has at most five sites.
-/

namespace D4Packing.Voronoi

open Set Metric Real D4Packing.CellBounds D4Packing.PackingBounds

/-- A set `T` of sites with a circumcenter, squared circumradius less than `2`, and every other site
strictly farther from the circumcenter than the sites of `T`. -/
structure Good (X : Set E4) (T : Set E4) : Prop where
  /-- The points of `T` are sites. -/
  sub : T ⊆ X
  /-- `T` is not empty. -/
  ne : T.Nonempty
  /-- `cc T` is a circumcenter of `T` with squared circumradius `cr2 T`. -/
  circ : Circ T (cc T) (cr2 T)
  /-- The squared circumradius is less than `2`. -/
  lt2 : cr2 T < 2
  /-- Every other site is strictly farther from the circumcenter than the sites of `T`. -/
  far : ∀ z ∈ X, z ∉ T → cr2 T < ‖z - cc T‖ ^ 2

theorem cc_singleton (p : E4) : cc ({p} : Set E4) = p := (circ_singleton p).cc_eq

theorem cr2_singleton (p : E4) : cr2 ({p} : Set E4) = 0 :=
  (circ_singleton p).cr2_eq (singleton_nonempty p)

theorem good_singleton {X : Set E4} (hX : PackingSet X) {p : E4} (hp : p ∈ X) : Good X {p} := by
  refine ⟨singleton_subset_iff.2 hp, singleton_nonempty p, ?_, ?_, ?_⟩
  · rw [cc_singleton, cr2_singleton]; exact circ_singleton p
  · rw [cr2_singleton]; norm_num
  · intro z hz hzp
    rw [cc_singleton, cr2_singleton]
    have h := hX z hz p hp (by simpa using hzp)
    rw [dist_eq_norm] at h
    have h0 : 0 < ‖z - p‖ := by linarith
    positivity

/-- Lemma 2.2 (c) and (e): a finite set of at least two sites on a sphere of radius less than `√2`
is `Good`. -/
theorem good_of_sphere (hsites : LemSites) {X : Set E4} (hX : PackingSet X) {T : Set E4}
    (hT : T ⊆ X)
    (hfin : T.Finite) {a b : E4} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) {o : E4} {r : ℝ}
    (hr : r < √2) (ho : ∀ x ∈ T, dist x o = r) : Good X T := by
  have : Fintype T := hfin.fintype
  have h2 : 2 ≤ Fintype.card T :=
    Fintype.one_lt_card_iff.2 ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hab (congrArg Subtype.val h)⟩
  obtain ⟨-, -, ⟨q, ρ, hcirc, -, -, -, -⟩, -, hv⟩ :=
    hsites T X Subtype.val hX Subtype.val_injective (fun i => hT i.2) h2 o r hr (fun i => ho i i.2)
  have hρ : 0 ≤ ρ := by rw [← hcirc.2 ⟨a, ha⟩]; exact dist_nonneg
  have hC : Circ T q (ρ ^ 2) := by
    refine ⟨?_, fun x hx => ?_⟩
    · have h := hcirc.1
      rwa [Subtype.range_coe] at h
    · rw [← dist_eq_norm]
      exact congrArg (fun t => t ^ 2) (hcirc.2 ⟨x, hx⟩)
  have hne : T.Nonempty := ⟨a, ha⟩
  have hr0 : 0 ≤ r := by rw [← ho a ha]; exact dist_nonneg
  have hpy := hC.pythag (a := o) (sa := r ^ 2) (fun x hx => by rw [← dist_eq_norm, ho x hx]) hne
  have hr2 : r ^ 2 < 2 := by
    have h1 := mul_self_lt_mul_self hr0 hr
    rw [Real.mul_self_sqrt (by norm_num)] at h1
    rw [sq]
    exact h1
  refine ⟨hT, hne, ?_, ?_, ?_⟩
  · rw [hC.cc_eq, hC.cr2_eq hne]; exact hC
  · rw [hC.cr2_eq hne]
    nlinarith [sq_nonneg ‖o - q‖]
  · intro z hz hzT
    rw [hC.cc_eq, hC.cr2_eq hne]
    have h1 := hv q ρ hcirc z hz (by simpa using hzT)
    rw [dist_eq_norm] at h1
    have h2 := mul_self_lt_mul_self hρ h1
    rw [sq, sq]
    exact h2

/-- A chain: an injective family of sites on a sphere of radius less than `√2` about some point
(for one site this is no condition). -/
structure Chain (X : Set E4) {k : ℕ} (x : Fin (k + 1) → E4) : Prop where
  /-- The sites are distinct. -/
  inj : Function.Injective x
  /-- They are sites of `X`. -/
  mem : ∀ i, x i ∈ X
  /-- They lie on a sphere of radius less than `√2`. -/
  small : ∃ o r, r < √2 ∧ ∀ i, dist (x i) o = r

variable {X : Set E4} {k : ℕ} {x : Fin (k + 1) → E4}

theorem pre_subset_range (i : ℕ) : pre x i ⊆ range x := fun _ ⟨j, _, h⟩ => ⟨j, h⟩

theorem pre_mono {i i' : ℕ} (h : i ≤ i') : pre x i ⊆ pre x i' :=
  fun _ ⟨j, hj, e⟩ => ⟨j, hj.trans h, e⟩

theorem zero_mem_pre (i : ℕ) : x 0 ∈ pre x i := ⟨0, by simp, rfl⟩

theorem pre_zero : pre x 0 = {x 0} := by
  ext y
  constructor
  · rintro ⟨j, hj, rfl⟩
    have : j = 0 := Fin.ext (by simpa using hj)
    rw [this]; rfl
  · rintro rfl
    exact zero_mem_pre 0

theorem pre_of_le {i : ℕ} (h : k ≤ i) : pre x i = range x := by
  refine Subset.antisymm (pre_subset_range i) ?_
  rintro _ ⟨j, rfl⟩
  exact ⟨j, by have := j.2; omega, rfl⟩

/-- Lemma 2.2 along an order: every initial set `{x₀, …, x_i}` of a chain is `Good`. -/
theorem Chain.good (hsites : LemSites) (hX : PackingSet X) (hc : Chain X x) (i :
    ℕ) : Good X (pre x i) := by
  by_cases h : 1 ≤ i ∧ 1 ≤ k
  · obtain ⟨o, r, hr, ho⟩ := hc.small
    have h1 : x ⟨1, by omega⟩ ∈ pre x i := ⟨⟨1, by omega⟩, h.1, rfl⟩
    have hne : x 0 ≠ x ⟨1, by omega⟩ := fun e => by
      have := congrArg Fin.val (hc.inj e)
      simp at this
    refine good_of_sphere hsites hX ?_ ((finite_range x).subset (pre_subset_range i))
      (zero_mem_pre i) h1 hne (o := o) hr ?_
    · rintro _ ⟨j, -, rfl⟩; exact hc.mem j
    · rintro _ ⟨j, -, rfl⟩; exact ho j
  · have e : pre x i = {x 0} := by
      ext y
      constructor
      · rintro ⟨j, hj, rfl⟩
        have : j = 0 := Fin.ext (by have := j.2; simp only [Fin.val_zero]; omega)
        rw [this]; rfl
      · rintro rfl
        exact zero_mem_pre i
    rw [e]
    exact good_singleton hX (hc.mem 0)

/-- A chain has at most five sites, by Lemma 2.2 (b). -/
theorem Chain.le_four (hsites : LemSites) (hX : PackingSet X) (hc : Chain X x) : k ≤ 4 := by
  by_contra hk
  obtain ⟨o, r, hr, ho⟩ := hc.small
  obtain ⟨-, ⟨-, h5⟩, -⟩ := hsites (Fin (k + 1)) X x hX hc.inj hc.mem (by simp; omega) o r hr ho
  simp at h5
  omega

theorem Chain.smallSet (hsites : LemSites) (hX : PackingSet X) (hc : Chain X x) (hk : 1 ≤ k) :
    SmallSet X x :=
  ⟨hX, hc.inj, hc.mem, by simp; omega, by have := hc.le_four hsites hX; simp; omega,
    by obtain ⟨o, r, hr, ho⟩ := hc.small; exact ⟨o, r, hr, ho⟩⟩

theorem chain_of_smallSet (h : SmallSet X x) : Chain X x :=
  ⟨h.inj, h.mem, by obtain ⟨o, r, hr, ho⟩ := h.small; exact ⟨o, r, hr, ho⟩⟩

end D4Packing.Voronoi
