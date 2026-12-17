/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Voronoi.Exit

/-!
# Proposition 2.9: the flags and `U_p` cover `Z_p`

Every point of the truncated cell `Z_p` lies in `U_p` or in the flags of an order that begins at
`p` (clause 3 of `StatedOnly.PropPartition`). The proof is the recursion of the proof of
Proposition 2.9, run backwards from the point: follow the ray from `p` through the point; each time
it leaves the cells of the sites met so far, a further site is met, and the recursion continues from
the circumcenter of the larger set. Lemma 2.2 enters as the hypothesis `LemSites`.
-/

namespace D4Packing.Voronoi

open MeasureTheory Metric Set Real D4Packing.CellBounds D4Packing.PackingBounds

variable {X : Set E4}

theorem convex_flag {k : ℕ} (x : Fin (k + 1) → E4) (a : E4) : Convex ℝ (flag x a) :=
  convex_convexHull ℝ _

/-- For at most four sites there is a unit vector orthogonal to their affine span. -/
theorem exists_unit_orth {k : ℕ} (x : Fin (k + 1) → E4) (hk : k ≤ 3) :
    ∃ u : E4, ‖u‖ = 1 ∧ ∀ v ∈ vectorSpan ℝ (range x), inner ℝ u v = 0 := by
  have h1 := finrank_vectorSpan_range_le ℝ x (Fintype.card_fin (k + 1))
  have h4 : Module.finrank ℝ E4 = 4 := finrank_euclideanSpace_fin
  have h2 : vectorSpan ℝ (range x) ≠ ⊤ := by
    intro h
    rw [h, finrank_top, h4] at h1
    omega
  have h3 : (vectorSpan ℝ (range x))ᗮ ≠ ⊥ := fun h => h2 (Submodule.orthogonal_eq_bot_iff.1 h)
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
  refine ⟨‖b‖⁻¹ • b, ?_, fun v hv => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hb0)]
  · rw [real_inner_smul_left, (Submodule.mem_orthogonal' _ _).1 hb v hv, mul_zero]

/-- Sites whose cells all contain `w`, at squared distance less than `2` from `w`, form a chain. -/
theorem chain_of_cells {k : ℕ} {x : Fin (k + 1) → E4} (hinj : Function.Injective x)
    (hmem : ∀ j, x j ∈ X) {w : E4} (hw : ∀ j, w ∈ voronoiCell X (x j))
    (h2 : ‖x 0 - w‖ ^ 2 < 2) : Chain X x := by
  refine ⟨hinj, hmem, w, dist (x 0) w, ?_, fun j => ?_⟩
  · rw [dist_eq_norm]
    by_contra h
    have h3 := mul_self_le_mul_self (Real.sqrt_nonneg 2) (not_lt.1 h)
    rw [Real.mul_self_sqrt (by norm_num), ← sq] at h3
    linarith
  · rw [dist_comm (x j) w, dist_comm (x 0) w]
    exact le_antisymm (hw j (x 0) (hmem 0)) (hw 0 (x j) (hmem j))

/-- A point in the cells of all the sites of an order is equidistant from them. -/
theorem equidist_of_cells {k : ℕ} {x : Fin (k + 1) → E4} (hmem : ∀ j, x j ∈ X) {w : E4}
    (hw : ∀ j, w ∈ voronoiCell X (x j)) : ∀ y ∈ range x, ‖y - w‖ ^ 2 = ‖w - x 0‖ ^ 2 := by
  rintro _ ⟨j, rfl⟩
  have h1 := (mem_voronoiCell_iff_sq.1 (hw j)) (x 0) (hmem 0)
  have h2 := (mem_voronoiCell_iff_sq.1 (hw 0)) (x j) (hmem j)
  rw [norm_sub_rev (x j) w]
  linarith

theorem Chain.affineIndependent (hsites : LemSites) (hX : PackingSet X) {k : ℕ}
    {x : Fin (k + 1) → E4}
    (hc : Chain X x) (hk : 1 ≤ k) : AffineIndependent ℝ x := by
  obtain ⟨o, r, hr, ho⟩ := hc.small
  obtain ⟨-, ⟨h, -⟩, -⟩ := hsites (Fin (k + 1)) X x hX hc.inj hc.mem (by simp; omega) o r hr ho
  exact h

/-- A point in the cells of five sites of a chain is their circumcenter (a vertex of the Voronoi
cell ends the recursion). -/
theorem eq_cc_of_five (hsites : LemSites) (hX : PackingSet X) {x : Fin (4 + 1) → E4}
    (hc : Chain X x)
    {w : E4} (hw : ∀ j, w ∈ voronoiCell X (x j)) : w = cc (range x) := by
  have G := hc.good hsites hX 4
  rw [pre_self] at G
  have horth := inner_vectorSpan_sub_eq_zero (equidist_of_cells hc.mem hw) G.circ.2
  have h4 : Module.finrank ℝ E4 = 4 := finrank_euclideanSpace_fin
  have htop : vectorSpan ℝ (range x) = ⊤ :=
    (hc.affineIndependent hsites hX (by norm_num)).vectorSpan_eq_top_of_card_eq_finrank_add_one
      (by rw [h4]; simp)
  have h0 := horth (w - cc (range x)) (by rw [htop]; exact Submodule.mem_top)
  rw [inner_self_eq_zero] at h0
  exact sub_eq_zero.1 h0

/-! ### Adding a site at the end of an order -/

section Snoc

variable {k : ℕ} (x : Fin (k + 1) → E4) (z : E4)

/-- The order `x₀, …, x_k, z`. -/
def ext1 : Fin (k + 1 + 1) → E4 := @Fin.snoc (k + 1) (fun _ => E4) x z

theorem ext1_castSucc (l : Fin (k + 1)) : ext1 x z l.castSucc = x l := by
  unfold ext1; simp

theorem ext1_last : ext1 x z (Fin.last (k + 1)) = z := by
  unfold ext1; simp

theorem ext1_zero : ext1 x z 0 = x 0 := by
  have := ext1_castSucc x z 0
  simpa using this

theorem pre_ext1 {j : ℕ} (hj : j ≤ k) : pre (ext1 x z) j = pre x j := by
  ext y
  constructor
  · rintro ⟨l, hl, rfl⟩
    revert hl
    refine Fin.lastCases (motive := fun l => (l : ℕ) ≤ j → ext1 x z l ∈ pre x j) ?_ ?_ l
    · intro hl
      simp only [Fin.val_last] at hl
      omega
    · intro l' hl
      rw [ext1_castSucc]
      exact ⟨l', by simpa using hl, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l.castSucc, by simpa using hl, ext1_castSucc x z l⟩

theorem ext1_injective (hinj : Function.Injective x) (hz : z ∉ range x) :
    Function.Injective (ext1 x z) := by
  intro a b
  refine Fin.lastCases (motive := fun a => ext1 x z a = ext1 x z b → a = b) ?_ ?_ a
  · refine Fin.lastCases
      (motive := fun b => ext1 x z (Fin.last (k + 1)) = ext1 x z b → Fin.last (k + 1) = b) ?_ ?_ b
    · intro _
      rfl
    · intro b' h
      rw [ext1_last, ext1_castSucc] at h
      exact absurd ⟨b', h.symm⟩ hz
  · intro a'
    refine Fin.lastCases
      (motive := fun b => ext1 x z a'.castSucc = ext1 x z b → a'.castSucc = b) ?_ ?_ b
    · intro h
      rw [ext1_last, ext1_castSucc] at h
      exact absurd ⟨a', h⟩ hz
    · intro b' h
      rw [ext1_castSucc, ext1_castSucc] at h
      rw [hinj h]

end Snoc

/-! ### One step of the walk, for an order -/

/-- One step of the recursion for an order of at most four sites. Let `w` lie in the cells of all
its sites, within distance `√2` of them. Then either `w` lies on the segment from their circumcenter
to an apex whose direction occurs, or on the segment from their circumcenter to a point `w'` that
lies in the cells of the order extended by one further site. -/
theorem walk_step (hsites : LemSites) (hX : PackingSet X) {k : ℕ} {x : Fin (k + 1) → E4}
    (hc : Chain X x) {w : E4} (hw : ∀ j, w ∈ voronoiCell X (x j)) (hw2 : ‖w - x 0‖ ^ 2 ≤ 2)
    (hk : k ≤ 3) :
    (∃ e ∈ apexDirs X x, w ∈ segment ℝ (cc (range x)) (apex x e)) ∨
    (∃ z w', Chain X (ext1 x z) ∧ (∀ j, w' ∈ voronoiCell X (ext1 x z j)) ∧
      ‖w' - x 0‖ ^ 2 ≤ 2 ∧ w ∈ segment ℝ (cc (range x)) w') := by
  have G := hc.good hsites hX k
  rw [pre_self] at G
  have horth : ∀ v ∈ vectorSpan ℝ (range x), inner ℝ v (w - cc (range x)) = 0 :=
    inner_vectorSpan_sub_eq_zero (equidist_of_cells hc.mem hw) G.circ.2
  obtain ⟨u, hu1, hu2, t0, ht0, hwu⟩ : ∃ u : E4, ‖u‖ = 1 ∧
      (∀ v ∈ vectorSpan ℝ (range x), inner ℝ u v = 0) ∧
      ∃ t0 : ℝ, 0 ≤ t0 ∧ w = cc (range x) + t0 • u := by
    by_cases hwq : w = cc (range x)
    · obtain ⟨u, hu1, hu2⟩ := exists_unit_orth x hk
      exact ⟨u, hu1, hu2, 0, le_rfl, by rw [zero_smul, add_zero]; exact hwq⟩
    · have hn : 0 < ‖w - cc (range x)‖ := norm_pos_iff.2 (sub_ne_zero.2 hwq)
      refine ⟨‖w - cc (range x)‖⁻¹ • (w - cc (range x)), ?_, ?_, ‖w - cc (range x)‖, hn.le, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      · intro v hv
        rw [real_inner_smul_left, real_inner_comm, horth v hv, mul_zero]
      · rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
        abel
  have hx0 : x 0 ∈ range x := mem_range_self 0
  have hq : qI x 0 k = cc (range x) := by simp only [qI, le_refl, ↓reduceIte, pre_self]
  have hs : sI x k = cr2 (range x) := by simp only [sI, le_refl, ↓reduceIte, pre_self]
  have hap : apex x u = cc (range x) + √(2 - cr2 (range x)) • u := by
    unfold apex
    rw [hq, hs]
  have hw' : cc (range x) + t0 • u ∈ voronoiCell X (x 0) := by
    rw [← hwu]
    exact hw 0
  have hw2' : ‖cc (range x) + t0 • u - x 0‖ ^ 2 ≤ 2 := by
    rw [← hwu]
    exact hw2
  rcases walk_core hX G hx0 hu1 hu2 hw' hw2' with
    ⟨h1, h2⟩ | ⟨z, hz, hzT, τ, hτ, hcells, hcz, hlt⟩
  · left
    refine ⟨u, ⟨⟨hu1, ?_⟩, fun i => ?_⟩, ?_⟩
    · rw [direction_affineSpan]
      exact hu2
    · rw [hap]
      exact h2 (x i) (mem_range_self i)
    · rw [hwu, hap]
      exact line_mem_of_convex (convex_segment _ _) ht0 h1 (left_mem_segment ℝ _ _)
        (right_mem_segment ℝ _ _)
  · right
    have hcells' : ∀ j, cc (range x) + τ • u ∈ voronoiCell X (ext1 x z j) := by
      intro j
      refine Fin.lastCases
        (motive := fun j => cc (range x) + τ • u ∈ voronoiCell X (ext1 x z j)) ?_ ?_ j
      · rw [ext1_last]
        exact hcz
      · intro l
        rw [ext1_castSucc]
        exact hcells (x l) (mem_range_self l)
    refine ⟨z, cc (range x) + τ • u, ?_, hcells', ?_, ?_⟩
    · refine chain_of_cells (ext1_injective x z hc.inj hzT) ?_ hcells' ?_
      · intro j
        refine Fin.lastCases (motive := fun j => ext1 x z j ∈ X) ?_ ?_ j
        · rw [ext1_last]
          exact hz
        · intro l
          rw [ext1_castSucc]
          exact hc.mem l
      · rw [ext1_zero]
        exact hlt (x 0) hx0
    · rw [norm_sub_rev]
      exact (hlt (x 0) hx0).le
    · rw [hwu]
      exact line_mem_of_convex (convex_segment _ _) ht0 hτ (left_mem_segment ℝ _ _)
        (right_mem_segment ℝ _ _)

/-! ### The recursion -/

/-- The state of the recursion after `i` steps: an order `x₀ = p, …, x_i` and a point `w` in the
cells of all its sites, within distance `√2` of `p`, such that `y` lies in the convex hull of `w`
and the circumcenters `q₀, …, q_{i-1}`. -/
def Lvl (X : Set E4) (p y : E4) (i : ℕ) : Prop :=
  ∃ (x : Fin (i + 1) → E4) (w : E4), Chain X x ∧ x 0 = p ∧ (∀ j, w ∈ voronoiCell X (x j)) ∧
    ‖w - p‖ ^ 2 ≤ 2 ∧ y ∈ convexHull ℝ (insert w {q | ∃ j, j < i ∧ cc (pre x j) = q})

/-- The point `y` lies in `U_p` or in the flags of an order that begins at `p`. -/
def Done (X : Set E4) (p y : E4) : Prop := y ∈ Uset X p ∨ ∃ a : OrdAll X p, y ∈ piece X a.2.1

theorem cc_pre_mem_flag {k : ℕ} (x : Fin (k + 1) → E4) (a : E4) (hk : k ≤ 4) {j : ℕ}
    (hj : j ≤ k) : cc (pre x j) ∈ flag x a := by
  have e : cc (pre x j) = qI x a j := by simp only [qI, hj, ↓reduceIte]
  rw [e]
  unfold flag
  apply subset_convexHull
  have hj4 : j ≤ 4 := hj.trans hk
  interval_cases j
  · rw [qI_zero]
    simp
  all_goals simp

theorem apex_mem_flag {k : ℕ} (x : Fin (k + 1) → E4) (a : E4) (hk : k < 4) : a ∈ flag x a := by
  have e : qI x a 4 = a := by simp only [qI, show ¬ 4 ≤ k by omega, ↓reduceIte]
  unfold flag
  apply subset_convexHull
  rw [e]
  simp

theorem lvl_zero {p y : E4} (hp : p ∈ X) (hy : y ∈ Zcell X p) : Lvl X p y 0 := by
  refine ⟨fun _ => p, y, ⟨fun a b _ => Fin.ext (by have := a.2; have := b.2; omega), fun _ => hp,
    p, 0, by positivity, fun _ => by simp⟩, rfl, fun _ => hy.1, ?_,
    subset_convexHull ℝ _ (mem_insert _ _)⟩
  have h := hy.2
  rw [mem_closedBall, dist_eq_norm] at h
  have h3 := mul_self_le_mul_self (norm_nonneg _) h
  rw [Real.mul_self_sqrt (by norm_num), ← sq] at h3
  exact h3

/-- One step of the recursion: after `i ≤ 3` steps, either `y` already lies in `U_p` or in a flag,
or one further site is added. -/
theorem lvl_step (hsites : LemSites) (hX : PackingSet X) {p y : E4} {i : ℕ} (hi : i ≤ 3)
    (h : Lvl X p y i) : Done X p y ∨ Lvl X p y (i + 1) := by
  obtain ⟨x, w, hc, hx0, hw, hw2, hy⟩ := h
  rw [← hx0] at hw2
  rcases walk_step hsites hX hc hw hw2 hi with ⟨e, he, hseg⟩ | ⟨z, w', hc', hw', hw2', hseg⟩
  · left
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      left
      have hys : y ∈ segment ℝ (cc (range x)) (apex x e) := by
        refine convexHull_min ?_ (convex_segment _ _) hy
        rintro v (rfl | ⟨j, hj, -⟩)
        · exact hseg
        · omega
      have hr : range x = {x 0} := by rw [← pre_self, pre_zero]
      have hap : apex x e = x 0 + √2 • e := by
        unfold apex
        rw [qI_zero, sI_zero, sub_zero]
      rw [hr, cc_singleton, hap, hx0] at hys
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hys
      have hcell := he.2 0
      rw [hap, hx0] at hcell
      refine ⟨e, ⟨he.1.1, hcell⟩, b * √2, ⟨mul_nonneg hb (Real.sqrt_nonneg 2),
        mul_le_of_le_one_left (Real.sqrt_nonneg 2) (by linarith)⟩, ?_⟩
      have ha' : a = 1 - b := by linarith
      rw [ha', smul_add, smul_smul]
      module
    · right
      have hqk : cc (range x) ∈ flag x (apex x e) := by
        rw [← pre_self]
        exact cc_pre_mem_flag x _ (by omega) le_rfl
      have hfl : y ∈ flag x (apex x e) := by
        refine convexHull_min ?_ (convex_flag x _) hy
        rintro v (rfl | ⟨j, hj, rfl⟩)
        · exact (convex_flag x _).segment_subset hqk (apex_mem_flag x _ (by omega)) hseg
        · exact cc_pre_mem_flag x _ (by omega) (by omega)
      refine ⟨⟨i, x, hc.smallSet hsites hX hpos, hx0⟩, ?_⟩
      show y ∈ piece X x
      unfold piece
      rw [ite_eq_right (by omega)]
      exact mem_iUnion₂.2 ⟨e, he, hfl⟩
  · right
    refine ⟨ext1 x z, w', hc', by rw [ext1_zero]; exact hx0, hw', by rw [← hx0]; exact hw2', ?_⟩
    refine convexHull_min ?_ (convex_convexHull ℝ _) hy
    have hqk : cc (range x) ∈
        convexHull ℝ (insert w' {q | ∃ j, j < i + 1 ∧ cc (pre (ext1 x z) j) = q}) :=
      subset_convexHull ℝ _ (mem_insert_of_mem _
        ⟨i, by omega, by rw [pre_ext1 x z le_rfl, pre_self]⟩)
    rintro v (rfl | ⟨j, hj, rfl⟩)
    · exact (convex_convexHull ℝ _).segment_subset hqk
        (subset_convexHull ℝ _ (mem_insert _ _)) hseg
    · exact subset_convexHull ℝ _ (mem_insert_of_mem _
        ⟨j, by omega, by rw [pre_ext1 x z (by omega)]⟩)

theorem lvl_four (hsites : LemSites) (hX : PackingSet X) {p y : E4} (h :
    Lvl X p y 4) : Done X p y := by
  obtain ⟨x, w, hc, hx0, hw, hw2, hy⟩ := h
  have hwq : w = cc (range x) := eq_cc_of_five hsites hX hc hw
  right
  refine ⟨⟨4, x, hc.smallSet hsites hX (by norm_num), hx0⟩, ?_⟩
  show y ∈ piece X x
  unfold piece
  rw [ite_eq_left rfl]
  refine convexHull_min ?_ (convex_flag x 0) hy
  rintro v (rfl | ⟨j, hj, rfl⟩)
  · rw [hwq, ← pre_self]
    exact cc_pre_mem_flag x 0 le_rfl le_rfl
  · exact cc_pre_mem_flag x 0 le_rfl (by omega)

/-- Part of Proposition 2.9, from Lemma 2.2: the truncated cell `Z_p` of a site `p` of a packing
set is contained in the union of `U_p` and the flags of the orders that begin at `p`. -/
theorem Zcell_subset_cover (hsites : LemSites) (hX : PackingSet X) {p : E4} (hp : p ∈ X) :
    Zcell X p ⊆ Uset X p ∪ ⋃ a : OrdAll X p, piece X a.2.1 := by
  intro y hy
  have key : Done X p y := by
    rcases lvl_step hsites hX (by norm_num) (lvl_zero hp hy) with h | h1
    · exact h
    rcases lvl_step hsites hX (by norm_num) h1 with h | h2
    · exact h
    rcases lvl_step hsites hX (by norm_num) h2 with h | h3
    · exact h
    rcases lvl_step hsites hX (by norm_num) h3 with h | h4
    · exact h
    exact lvl_four hsites hX h4
  rcases key with h | ⟨a, ha⟩
  · exact Or.inl h
  · exact Or.inr (mem_iUnion.2 ⟨a, ha⟩)

/-- Clause 3 of `StatedOnly.PropPartition` (Proposition 2.9): up to a null set, `Z_p` is covered
by `U_p` and the flags. -/
theorem volume_Zcell_diff_cover (hsites : LemSites) (hX : PackingSet X) {p : E4} (hp : p ∈ X) :
    volume (Zcell X p \ (Uset X p ∪ ⋃ a : OrdAll X p, piece X a.2.1)) = 0 := by
  rw [sdiff_eq_empty.2 (Zcell_subset_cover hsites hX hp), measure_empty]

end D4Packing.Voronoi
