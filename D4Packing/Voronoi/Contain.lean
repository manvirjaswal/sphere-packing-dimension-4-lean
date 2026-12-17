/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Voronoi.FlagGeom

/-!
# Proposition 2.9: the containments

Clauses 1 and 2 of `StatedOnly.PropPartition`, the Lean statement of Proposition 2.9: the flags of
an order lie in the truncated cell `Z_p` of its first site `p`, `U_p ⊆ Z_p`, and the set of apex
directions of an order is closed and the same for all orders of its set of sites. Lemma 2.2 enters
as the hypothesis `LemSites`.
-/

namespace D4Packing.Voronoi

open MeasureTheory Metric Set Real D4Packing.CellBounds D4Packing.PackingBounds

variable {X : Set E4} {k : ℕ} {x : Fin (k + 1) → E4}

theorem norm_le_sqrt_two {v : E4} (h : ‖v‖ ^ 2 ≤ 2) : ‖v‖ ≤ √2 := by
  rw [← Real.sqrt_sq (norm_nonneg v)]
  exact Real.sqrt_le_sqrt h

theorem mem_Zcell_of {y p : E4} (h1 : y ∈ voronoiCell X p) (h2 : ‖y - p‖ ^ 2 ≤ 2) :
    y ∈ Zcell X p :=
  ⟨h1, by rw [mem_closedBall, dist_eq_norm]; exact norm_le_sqrt_two h2⟩

theorem convex_Zcell (X : Set E4) (p : E4) : Convex ℝ (Zcell X p) :=
  (convex_voronoiCell X p).inter (convex_closedBall p _)

/-- The circumcenter of a set `T` with `Good X T` lies in the Voronoi cell of each site of `T`. -/
theorem cc_mem_voronoiCell {T : Set E4} (G : Good X T) {p : E4} (hp : p ∈ T) :
    cc T ∈ voronoiCell X p := by
  rw [mem_voronoiCell_iff_sq]
  intro z hz
  rw [norm_sub_rev (cc T) p, norm_sub_rev (cc T) z, G.circ.2 p hp]
  by_cases hzT : z ∈ T
  · rw [G.circ.2 z hzT]
  · exact (G.far z hz hzT).le

section

variable (hsites : LemSites) (hX : PackingSet X) (hc : Chain X x)
include hsites hX hc

theorem qI_mem_Zcell {a : E4} (ha : k < 4 → a ∈ voronoiCell X (x 0) ∧ IsApexPt x a) {i : ℕ}
    (hi : i ≤ 4) : qI x a i ∈ Zcell X (x 0) := by
  by_cases h : i ≤ k
  · have G := hc.good hsites hX i
    simp only [qI, h, ↓reduceIte]
    refine mem_Zcell_of (cc_mem_voronoiCell G (zero_mem_pre i)) ?_
    rw [norm_sub_rev, G.circ.2 _ (zero_mem_pre i)]
    exact G.lt2.le
  · simp only [qI, h, ↓reduceIte]
    obtain ⟨h1, h2⟩ := ha (by omega)
    exact mem_Zcell_of h1 (by rw [norm_sub_rev, h2 0])

/-- A flag lies in the truncated cell of its first site (end of Section 2.3: each flag lies in the
Voronoi cell of its first site). -/
theorem flag_subset_Zcell {a : E4} (ha : k < 4 → a ∈ voronoiCell X (x 0) ∧ IsApexPt x a) :
    flag x a ⊆ Zcell X (x 0) := by
  refine convexHull_min ?_ (convex_Zcell X (x 0))
  have h0 : x 0 ∈ Zcell X (x 0) := by
    have := qI_mem_Zcell hsites hX hc ha (i := 0) (by norm_num)
    rwa [qI_zero] at this
  intro y hy
  simp only [mem_insert_iff, mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact qI_mem_Zcell hsites hX hc ha (by norm_num)
  · exact qI_mem_Zcell hsites hX hc ha (by norm_num)
  · exact qI_mem_Zcell hsites hX hc ha (by norm_num)
  · exact qI_mem_Zcell hsites hX hc ha (by norm_num)

/-- Part of Proposition 2.9: the flags of an order lie in `Z_p`, `p` its first site. -/
theorem piece_subset_Zcell : piece X x ⊆ Zcell X (x 0) := by
  unfold piece
  split_ifs with hk
  · exact flag_subset_Zcell hsites hX hc (fun h => by omega)
  · refine iUnion₂_subset fun e he => ?_
    exact flag_subset_Zcell hsites hX hc (fun _ => ⟨he.2 0, isApexPt_apex hsites hX hc he.1⟩)

end

/-- Part of Proposition 2.9: `U_p ⊆ Z_p`. -/
theorem Uset_subset_Zcell (X : Set E4) (p : E4) : Uset X p ⊆ Zcell X p := by
  rintro y ⟨u, ⟨hu, hcell⟩, t, ⟨ht0, ht1⟩, rfl⟩
  have h2 : (0 : ℝ) < √2 := by positivity
  have h3 : t / √2 * √2 = t := div_mul_cancel₀ t h2.ne'
  refine ⟨?_, ?_⟩
  · have e : p + t • u = (1 - t / √2) • p + (t / √2) • (p + √2 • u) := by
      rw [smul_add, smul_smul, h3]
      module
    rw [e]
    exact convex_voronoiCell X p (self_mem_voronoiCell X p) hcell
      (by rw [sub_nonneg, div_le_one h2]; exact ht1) (by positivity) (by ring)
  · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
      Real.norm_eq_abs, abs_of_nonneg ht0]
    exact ht1

/-- The apex directions of an order depend only on its set of sites (Proposition 2.9: the flags of
all orders of `S` occur with the same apex directions). -/
theorem apexDirs_perm (X : Set E4) (x : Fin (k + 1) → E4) (σ : Equiv.Perm (Fin (k + 1))) :
    apexDirs X (x ∘ σ) = apexDirs X x := by
  have hr : range (x ∘ σ) = range x := σ.surjective.range_comp x
  have key : ∀ e, apex (x ∘ σ) e = apex x e := by
    intro e
    simp only [apex, qI, sI, le_refl, ↓reduceIte, pre_self, hr]
  have hd : ∀ e, IsApexDir (x ∘ σ) e ↔ IsApexDir x e := by
    intro e
    unfold IsApexDir
    rw [hr]
  ext e
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(hd e).1 h1, fun i => ?_⟩
    have := h2 (σ.symm i)
    rwa [key, Function.comp_apply, Equiv.apply_symm_apply] at this
  · rintro ⟨h1, h2⟩
    refine ⟨(hd e).2 h1, fun i => ?_⟩
    rw [key]
    exact h2 (σ i)

theorem isClosed_apexDirs (X : Set E4) (x : Fin (k + 1) → E4) : IsClosed (apexDirs X x) := by
  have h1 : IsClosed {e : E4 | ‖e‖ = 1} := isClosed_eq continuous_norm continuous_const
  have h2 : IsClosed {e : E4 | ∀ w ∈ (affineSpan ℝ (range x)).direction, inner ℝ e w = 0} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun w => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) continuous_const
  have h3 : ∀ i, IsClosed {e : E4 | apex x e ∈ voronoiCell X (x i)} := fun i =>
    IsClosed.preimage (f := fun e => apex x e) (by unfold apex; fun_prop)
      (isClosed_voronoiCell X (x i))
  have e : apexDirs X x = ({e : E4 | ‖e‖ = 1} ∩
      {e : E4 | ∀ w ∈ (affineSpan ℝ (range x)).direction, inner ℝ e w = 0}) ∩
      ⋂ i, {e : E4 | apex x e ∈ voronoiCell X (x i)} := by
    ext e
    simp only [apexDirs, IsApexDir, mem_inter_iff, mem_iInter]
    rfl
  rw [e]
  exact (h1.inter h2).inter (isClosed_iInter h3)

theorem measurableSet_apexDirs (X : Set E4) (x : Fin (k + 1) → E4) :
    MeasurableSet (apexDirs X x) := (isClosed_apexDirs X x).measurableSet

/-- Clauses 1 and 2 of `StatedOnly.PropPartition` (Proposition 2.9), from Lemma 2.2. -/
theorem prop_partition_containments (hsites : LemSites) (X : Set E4) (hX : PackingSet X) (p : E4) :
    (∀ a : OrdAll X p, piece X a.2.1 ⊆ Zcell X p ∧ MeasurableSet (apexDirs X a.2.1) ∧
      ∀ σ : Equiv.Perm (Fin (a.1 + 1)), apexDirs X (a.2.1 ∘ σ) = apexDirs X a.2.1) ∧
    Uset X p ⊆ Zcell X p := by
  refine ⟨fun a => ⟨?_, measurableSet_apexDirs X _, apexDirs_perm X _⟩, Uset_subset_Zcell X p⟩
  have h := piece_subset_Zcell hsites hX (chain_of_smallSet a.2.2.1)
  rwa [a.2.2.2] at h

end D4Packing.Voronoi
