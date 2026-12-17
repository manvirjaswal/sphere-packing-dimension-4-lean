/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib.Analysis.Convex.Join
import D4Packing.Voronoi.Disjoint

/-!
# Proposition 2.9: interior points of a flag carry a walk

For clauses 4 and 5 of `StatedOnly.PropPartition`: every point `y` of a flag is reached from its
first vertex through points `Y₁, …, Y₄`, peeling off the vertices one at a time, and when the
peeling weights lie strictly between `0` and `1` the point carries a walk (`Cert`). Lemma 2.2
enters as the hypothesis `LemSites`.
-/

namespace D4Packing.Voronoi

open MeasureTheory Metric Set Real D4Packing.CellBounds D4Packing.PackingBounds

variable {X : Set E4}

/-- A point of the convex hull of `c` and `S` lies on a segment from `c` to the convex hull of
`S`. -/
theorem peel {c : E4} {S : Set E4} (hS : S.Nonempty) {y : E4}
    (hy : y ∈ convexHull ℝ (insert c S)) :
    ∃ w ∈ convexHull ℝ S, ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ y = c + θ • (w - c) := by
  rw [convexHull_insert hS, mem_convexJoin] at hy
  obtain ⟨c', hc', w, hw, hyseg⟩ := hy
  rw [mem_singleton_iff.1 hc', segment_eq_image'] at hyseg
  obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := hyseg
  exact ⟨w, hw, θ, h0, h1, rfl⟩

theorem mem_of_convex_step {S : Set E4} (hS : Convex ℝ S) {v w : E4} (hv : v ∈ S) (hw : w ∈ S)
    {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : v + θ • (w - v) ∈ S :=
  hS.segment_subset hv hw (by rw [segment_eq_image']; exact ⟨θ, ⟨h0, h1⟩, rfl⟩)

/-- The squared distance to a point is convex along a segment. -/
theorem sq_norm_step_le (v w p : E4) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ‖v + θ • (w - v) - p‖ ^ 2 ≤ (1 - θ) * ‖v - p‖ ^ 2 + θ * ‖w - p‖ ^ 2 := by
  have e : v + θ • (w - v) - p = (1 - θ) • (v - p) + θ • (w - p) := by module
  have h2 := norm_sub_sq_real (v - p) (w - p)
  have h3 := mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg ‖(v - p) - (w - p)‖)
  rw [h2] at h3
  rw [e, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, inner_smul_right, mul_pow,
    mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  nlinarith

/-- Peeling a flag: a point `y` of a flag is `Y 0` for points `Y 1, …, Y 4` with `Y 4` the last
vertex and `Y i` on the segment from the vertex `q_i` to `Y (i + 1)`. -/
theorem flag_peel {k : ℕ} (x : Fin (k + 1) → E4) (a : E4) {y : E4} (hy : y ∈ flag x a) :
    ∃ Y : ℕ → E4, ∃ θ : ℕ → ℝ, Y 0 = y ∧ Y 4 = qI x a 4 ∧
      ∀ i, i < 4 → 0 ≤ θ i ∧ θ i ≤ 1 ∧ Y i = qI x a i + θ i • (Y (i + 1) - qI x a i) := by
  unfold flag at hy
  obtain ⟨w1, hw1, θ0, h00, h01, e0⟩ := peel (by simp) hy
  obtain ⟨w2, hw2, θ1, h10, h11, e1⟩ := peel (by simp) hw1
  obtain ⟨w3, hw3, θ2, h20, h21, e2⟩ := peel (by simp) hw2
  obtain ⟨w4, hw4, θ3, h30, h31, e3⟩ := peel (by simp) hw3
  rw [convexHull_singleton, mem_singleton_iff] at hw4
  have e0' : y = qI x a 0 + θ0 • (w1 - qI x a 0) := by rw [qI_zero]; exact e0
  refine ⟨fun i => match i with | 0 => y | 1 => w1 | 2 => w2 | 3 => w3 | _ => w4,
    fun i => match i with | 0 => θ0 | 1 => θ1 | 2 => θ2 | _ => θ3, rfl, hw4, ?_⟩
  intro i hi
  interval_cases i
  · exact ⟨h00, h01, e0'⟩
  · exact ⟨h10, h11, e1⟩
  · exact ⟨h20, h21, e2⟩
  · exact ⟨h30, h31, e3⟩

variable {k : ℕ} {x : Fin (k + 1) → E4}

theorem qI_mem_cell (hsites : LemSites) (hX : PackingSet X) (hc : Chain X x) {a : E4}
    (hacell : k < 4 → ∀ t ∈ range x, a ∈ voronoiCell X t) {i : ℕ} (hi : i ≤ 4) {t : E4}
    (ht : t ∈ pre x i) : qI x a i ∈ voronoiCell X t := by
  by_cases h : i ≤ k
  · simp only [qI, h, ↓reduceIte]
    exact cc_mem_voronoiCell (hc.good hsites hX i) ht
  · simp only [qI, h, ↓reduceIte]
    exact hacell (by omega) t (pre_subset_range i ht)

theorem sI_le_two (hsites : LemSites) (hX : PackingSet X) (hc : Chain X x) (i : ℕ) :
    sI x i ≤ 2 := by
  unfold sI
  split_ifs
  · exact (hc.good hsites hX i).lt2.le
  · exact le_rfl

theorem sI_lt_two (hsites : LemSites) (hX : PackingSet X) (hc : Chain X x) {i : ℕ} (hi : i ≤ k) :
    sI x i < 2 := by
  simp only [sI, hi, ↓reduceIte]
  exact (hc.good hsites hX i).lt2

theorem sq_qI_sub (hsites : LemSites) (hX : PackingSet X) (hc : Chain X x) {a : E4}
    (ha : k < 4 → IsApexPt x a) {i : ℕ} (hi : i ≤ 4) : ‖qI x a i - x 0‖ ^ 2 = sI x i := by
  rw [norm_sub_rev]
  exact sq_dist_qI hsites hX hc ha hi (x 0) (zero_mem_pre i)

section CertOf

variable (hsites : LemSites) (hX : PackingSet X) (hc : Chain X x) {a : E4}
  (ha : k < 4 → IsApexPt x a) (hacell : k < 4 → ∀ t ∈ range x, a ∈ voronoiCell X t)
  {Y : ℕ → E4} {θ : ℕ → ℝ} (hY4 : Y 4 = qI x a 4)
  (hstep : ∀ i, i < 4 → 0 ≤ θ i ∧ θ i ≤ 1 ∧ Y i = qI x a i + θ i • (Y (i + 1) - qI x a i))
include hsites hX hc ha hacell hY4 hstep

omit ha in
theorem walk_cell : ∀ i, i ≤ 4 → ∀ t ∈ pre x i, Y i ∈ voronoiCell X t := by
  have base : ∀ t ∈ pre x 4, Y 4 ∈ voronoiCell X t := fun t ht => by
    rw [hY4]
    exact qI_mem_cell hsites hX hc hacell le_rfl ht
  have down : ∀ i, i < 4 → (∀ t ∈ pre x (i + 1), Y (i + 1) ∈ voronoiCell X t) →
      ∀ t ∈ pre x i, Y i ∈ voronoiCell X t := by
    intro i hi h t ht
    obtain ⟨h0, h1, e⟩ := hstep i hi
    rw [e]
    exact mem_of_convex_step (convex_voronoiCell X t) (qI_mem_cell hsites hX hc hacell hi.le ht)
      (h t (pre_mono (Nat.le_succ i) ht)) h0 h1
  have P3 := down 3 (by norm_num) base
  have P2 := down 2 (by norm_num) P3
  have P1 := down 1 (by norm_num) P2
  have P0 := down 0 (by norm_num) P1
  intro i hi
  interval_cases i
  · exact P0
  · exact P1
  · exact P2
  · exact P3
  · exact base

omit hacell in
theorem walk_le2 : ∀ i, i ≤ 4 → ‖Y i - x 0‖ ^ 2 ≤ 2 := by
  have base : ‖Y 4 - x 0‖ ^ 2 ≤ 2 := by
    rw [hY4, sq_qI_sub hsites hX hc ha le_rfl]
    exact sI_le_two hsites hX hc 4
  have down : ∀ i, i < 4 → ‖Y (i + 1) - x 0‖ ^ 2 ≤ 2 → ‖Y i - x 0‖ ^ 2 ≤ 2 := by
    intro i hi h
    obtain ⟨h0, h1, e⟩ := hstep i hi
    have h2 := sq_norm_step_le (qI x a i) (Y (i + 1)) (x 0) h0 h1
    rw [sq_qI_sub hsites hX hc ha hi.le] at h2
    have h3 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (sI_le_two hsites hX hc i))
    have h4 := mul_nonneg h0 (sub_nonneg.2 h)
    rw [e]
    nlinarith
  have P3 := down 3 (by norm_num) base
  have P2 := down 2 (by norm_num) P3
  have P1 := down 1 (by norm_num) P2
  have P0 := down 0 (by norm_num) P1
  intro i hi
  interval_cases i
  · exact P0
  · exact P1
  · exact P2
  · exact P3
  · exact base

omit hsites hX hc ha hacell in
theorem walk_apex (hk : k < 4) : ∀ i, k < i → i ≤ 4 → Y i = a := by
  have base : Y 4 = a := by
    rw [hY4]
    simp only [qI, show ¬ 4 ≤ k by omega, ↓reduceIte]
  have down : ∀ i, i < 4 → (k < i + 1 → Y (i + 1) = a) → k < i → Y i = a := by
    intro i hi h hki
    obtain ⟨-, -, e⟩ := hstep i hi
    have hq : qI x a i = a := by simp only [qI, show ¬ i ≤ k by omega, ↓reduceIte]
    rw [e, hq, h (by omega), sub_self, smul_zero, add_zero]
  have P3 := down 3 (by norm_num) (fun _ => base)
  have P2 := down 2 (by norm_num) P3
  have P1 := down 1 (by norm_num) P2
  intro i hki hi
  interval_cases i
  · omega
  · exact P1 hki
  · exact P2 hki
  · exact P3 hki
  · exact base

/-- A point of a flag whose peeling weights lie strictly between `0` and `1` carries a walk. -/
theorem cert_of_inner (hk4 : k ≤ 4) (hpos : ∀ i, i ≤ k → i < 4 → 0 < θ i)
    (hlt1 : ∀ i, 1 ≤ i → i ≤ k → i < 4 → θ i < 1) : Cert X x a Y := by
  have hqk : ∀ i, i ≤ k → qI x a i = cc (pre x i) := fun i hi => by
    simp only [qI, hi, ↓reduceIte]
  refine ⟨fun i hi t ht => walk_cell hsites hX hc hacell hY4 hstep i (by omega) t ht, ?_, ?_, ?_,
      ?_⟩
  · intro i hi
    obtain ⟨-, -, e⟩ := hstep i (by omega)
    rw [hqk i hi.le] at e
    exact ⟨θ i, hpos i hi.le (by omega), e⟩
  · intro i hi1 hik z hz hzT
    have G := hc.good hsites hX i
    have hfar := G.far z hz hzT
    have hp := G.circ.2 (x 0) (zero_mem_pre i)
    rw [norm_sub_rev] at hfar hp
    by_cases h4 : i < 4
    · obtain ⟨h0, -, e⟩ := hstep i h4
      rw [hqk i hik] at e
      have hθ1 := hlt1 i hi1 hik h4
      have hw : Y (i + 1) ∈ voronoiCell X (x 0) :=
        walk_cell hsites hX hc hacell hY4 hstep (i + 1) (by omega) _ (zero_mem_pre _)
      have s1 := sq_sub_line (cc (pre x i)) (Y (i + 1) - cc (pre x i)) z (x 0) (θ i)
      have s2 := sq_sub_line (cc (pre x i)) (Y (i + 1) - cc (pre x i)) z (x 0) 1
      have e1 : cc (pre x i) + (1 : ℝ) • (Y (i + 1) - cc (pre x i)) = Y (i + 1) := by
        rw [one_smul]; abel
      rw [e1] at s2
      have h3 := (mem_voronoiCell_iff_sq.1 hw) z hz
      have p1 := mul_pos (sub_pos.2 hθ1)
        (show 0 < ‖cc (pre x i) - z‖ ^ 2 - ‖cc (pre x i) - x 0‖ ^ 2 by linarith)
      have p2 := mul_nonneg h0
        (show 0 ≤ ‖cc (pre x i) - z‖ ^ 2 - ‖cc (pre x i) - x 0‖ ^ 2
          - 2 * 1 * inner ℝ (Y (i + 1) - cc (pre x i)) (z - x 0) by linarith)
      rw [e]
      nlinarith
    · have hi4 : i = 4 := by omega
      subst hi4
      rw [hY4, hqk 4 hik, hp]
      exact hfar
  · intro i hi1 hik
    by_cases h4 : i < 4
    · obtain ⟨h0, h1, e⟩ := hstep i h4
      have h2 := sq_norm_step_le (qI x a i) (Y (i + 1)) (x 0) h0 h1
      rw [sq_qI_sub hsites hX hc ha h4.le] at h2
      have hN := walk_le2 hsites hX hc ha hY4 hstep (i + 1) (by omega)
      have p1 := mul_pos (sub_pos.2 (hlt1 i hi1 hik h4)) (sub_pos.2 (sI_lt_two hsites hX hc hik))
      have p2 := mul_nonneg h0 (sub_nonneg.2 hN)
      rw [e]
      nlinarith
    · have hi4 : i = 4 := by omega
      subst hi4
      rw [hY4, sq_qI_sub hsites hX hc ha le_rfl]
      exact sI_lt_two hsites hX hc hik
  · intro hk
    obtain ⟨-, -, e⟩ := hstep k hk
    rw [walk_apex hY4 hstep hk (k + 1) (by omega) (by omega), hqk k le_rfl] at e
    exact ⟨θ k, hpos k le_rfl hk, e⟩

end CertOf

end D4Packing.Voronoi
