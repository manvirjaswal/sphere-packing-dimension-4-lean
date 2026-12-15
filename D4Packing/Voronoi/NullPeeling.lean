/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Voronoi.Null

/-!
# Convex conditions along the peeling of a flag, and two null sets

For the null sets in the proof of Proposition 2.9: a convex condition satisfied by the vertices of
a flag passes to the points obtained by peeling it when a peeling weight is `0` or `1`; the affine
span of at most four sites is a null set; and one cone through `q_{k-1}` (`coneK`) contains, for all
apex directions at once, the faces of the flags opposite the last circumcenter `q_k`, and is a null
set.
-/

namespace D4Packing.Voronoi

open MeasureTheory Metric Set Real D4Packing.CellBounds D4Packing.PackingBounds

variable {X : Set E4} {k : ℕ} {x : Fin (k + 1) → E4}

theorem qI_eq {j : ℕ} (hj : j ≤ k) (a a' : E4) : qI x a j = qI x a' j := by
  simp only [qI, hj, ↓reduceIte]

section Peel

variable {a : E4} {Y : ℕ → E4} {θ : ℕ → ℝ} (hY4 : Y 4 = qI x a 4)
  (hstep : ∀ i, i < 4 → 0 ≤ θ i ∧ θ i ≤ 1 ∧ Y i = qI x a i + θ i • (Y (i + 1) - qI x a i))
include hY4 hstep

/-- If the weight at `i` is `1`, the point lies in every convex set that contains the other
vertices. -/
theorem walk_skip {N : Set E4} (hN : Convex ℝ N) {i : ℕ} (hi : i < 4) (hθ : θ i = 1)
    (hv : ∀ j, j ≤ 4 → j ≠ i → qI x a j ∈ N) : Y 0 ∈ N := by
  have base : Y 4 ∈ N := by
    rw [hY4]
    exact hv 4 le_rfl (by omega)
  have down : ∀ j, j < 4 → Y (j + 1) ∈ N → Y j ∈ N := by
    intro j hj h
    obtain ⟨h0, h1, e⟩ := hstep j hj
    by_cases hji : j = i
    · have e2 : qI x a j + (1 : ℝ) • (Y (j + 1) - qI x a j) = Y (j + 1) := by
        rw [one_smul]; abel
      have hθj : θ j = 1 := by rw [hji]; exact hθ
      rw [e, hθj, e2]
      exact h
    · rw [e]
      exact mem_of_convex_step hN (hv j hj.le hji) h h0 h1
  exact down 0 (by norm_num) (down 1
      (by norm_num) (down 2 (by norm_num) (down 3 (by norm_num) base)))

omit hY4 in
/-- If the weight at `i` is `0`, the point lies in every convex set that contains `q₀, …, q_i`. -/
theorem walk_stop {N : Set E4} (hN : Convex ℝ N) {i : ℕ} (hi : i < 4) (hθ : θ i = 0)
    (hv : ∀ j, j ≤ i → qI x a j ∈ N) : Y 0 ∈ N := by
  have base : Y i ∈ N := by
    obtain ⟨-, -, e⟩ := hstep i hi
    rw [e, hθ, zero_smul, add_zero]
    exact hv i le_rfl
  have down : ∀ j, j < i → Y (j + 1) ∈ N → Y j ∈ N := by
    intro j hj h
    obtain ⟨h0, h1, e⟩ := hstep j (by omega)
    rw [e]
    exact mem_of_convex_step hN (hv j hj.le) h h0 h1
  interval_cases i
  · exact base
  · exact down 0 (by norm_num) base
  · exact down 0 (by norm_num) (down 1 (by norm_num) base)
  · exact down 0 (by norm_num) (down 1 (by norm_num) (down 2 (by norm_num) base))

end Peel

/-- The sites `x₀, …, x_i` as a family indexed by `Fin (i + 1)` (with repetitions if `i > k`). -/
def preFam (x : Fin (k + 1) → E4) (i : ℕ) : Fin (i + 1) → E4 :=
  fun l => x ⟨min l k, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem range_preFam (x : Fin (k + 1) → E4) (i : ℕ) : range (preFam x i) = pre x i := by
  ext y
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨⟨min l k, Nat.lt_succ_of_le (min_le_right _ _)⟩,
      (min_le_left _ _).trans (by have := l.2; omega), rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, by omega⟩, congrArg x (Fin.ext
        (min_eq_left (by have := j.2; show (j : ℕ) ≤ k; omega)))⟩

/-- The affine span of at most four sites is a null set. -/
theorem volume_affineSpan_pre (x : Fin (k + 1) → E4) {i : ℕ} (hi : i ≤ 3) :
    volume (affineSpan ℝ (pre x i) : Set E4) = 0 := by
  rw [← range_preFam x i]
  refine Measure.addHaar_affineSubspace volume _ fun htop => ?_
  have h1 := finrank_vectorSpan_range_le ℝ (preFam x i) (Fintype.card_fin (i + 1))
  have h4 : Module.finrank ℝ E4 = 4 := finrank_euclideanSpace_fin
  rw [← direction_affineSpan, htop, AffineSubspace.direction_top, finrank_top, h4] at h1
  omega

/-- A cone `ρ ⟨w - q, b⟩ = |b|² |P (w - q)|`, with `P b = 0`, meets each line of direction `b` at
most once, so it is a null set. -/
theorem volume_cone_null (P : E4 →L[ℝ] E4) (q b : E4) {ρ : ℝ} (hρ : 0 < ρ) (hb : b ≠ 0)
    (hPb : P b = 0) : volume {w : E4 | ρ * inner ℝ (w - q) b = ‖b‖ ^ 2 * ‖P (w - q)‖} = 0 := by
  refine measure_null_of_line_inter volume ?_ b ?_
  · exact (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet
  · intro w hw t ht
    have hw' : ρ * inner ℝ (w - q) b = ‖b‖ ^ 2 * ‖P (w - q)‖ := hw
    have ht' : ρ * inner ℝ (w + t • b - q) b = ‖b‖ ^ 2 * ‖P (w + t • b - q)‖ := ht
    have e : w + t • b - q = (w - q) + t • b := by abel
    rw [e, map_add, map_smul, hPb, smul_zero, add_zero, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at ht'
    have hb2 : 0 < ‖b‖ ^ 2 := pow_pos (norm_pos_iff.2 hb) 2
    have h1 : ρ * (t * ‖b‖ ^ 2) = 0 := by linarith
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h hρ.ne'
    · rcases mul_eq_zero.1 h with h | h
      · exact h
      · exact absurd h hb2.ne'

/-- The orthogonal projection onto the orthogonal complement of the span of the sites. -/
noncomputable def Pperp (x : Fin (k + 1) → E4) : E4 →L[ℝ] E4 :=
  ((vectorSpan ℝ (range x))ᗮ).starProjection

theorem Pperp_span {v : E4} (hv : v ∈ vectorSpan ℝ (range x)) : Pperp x v = 0 :=
  (Submodule.starProjection_apply_eq_zero_iff _).2 (Submodule.le_orthogonal_orthogonal _ hv)

theorem Pperp_apex {e : E4} (he : IsApexDir x e) : Pperp x e = e :=
  Submodule.starProjection_eq_self_iff.2
    ((Submodule.mem_orthogonal' _ _).2 (by rw [← direction_affineSpan]; exact he.2))

/-- The cone through `q_{k-1}` that contains, for every apex direction, the face of the flag
opposite `q_k`. -/
noncomputable def coneK (x : Fin (k + 1) → E4) : Set E4 :=
  {w | √(2 - sI x k) * inner ℝ (w - qI x 0 (k - 1)) (qI x 0 k - qI x 0 (k - 1))
    = ‖qI x 0 k - qI x 0 (k - 1)‖ ^ 2 * ‖Pperp x (w - qI x 0 (k - 1))‖}

theorem volume_coneK (hsites : LemSites) (hX : PackingSet X) (hc : Chain X x) (hk : 1 ≤ k) :
    volume (coneK x) = 0 := by
  have hk4 := hc.le_four hsites hX
  refine volume_cone_null (Pperp x) _ _ ?_ ?_ ?_
  · exact Real.sqrt_pos.2 (by linarith [sI_lt_two hsites hX hc (le_refl k)])
  · have G := hc.good hsites hX (k - 1)
    have G' := hc.good hsites hX k
    have hz := G.far _ (hc.mem ⟨k - 1 + 1, by omega⟩) (not_mem_pre hc.inj (by omega))
    have hz' := G'.circ.2 (x ⟨k - 1 + 1, by omega⟩) ⟨⟨k - 1 + 1, by omega⟩, by simp; omega, rfl⟩
    have h0 := G.circ.2 (x 0) (zero_mem_pre _)
    have h0' := G'.circ.2 (x 0) (zero_mem_pre _)
    simp only [qI, le_refl, show k - 1 ≤ k by omega, ↓reduceIte]
    intro h
    rw [sub_eq_zero.1 h] at hz' h0'
    linarith
  · refine Pperp_span ?_
    have h := qI_sub_mem hsites hX hc (a := (0 : E4)) (l := k) (l' := k - 1) (m := k) le_rfl
      (by omega) le_rfl (by omega)
    rwa [pre_self] at h

end D4Packing.Voronoi
