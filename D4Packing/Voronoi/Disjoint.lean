/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Voronoi.Cover

/-!
# Proposition 2.9: the flags of different orders do not overlap

The core of clauses 4 and 5 of `StatedOnly.PropPartition`. A point `y` of a flag with positive
weights on the circumcenters and on the apex carries a walk `Y₀ = y, Y₁, …, Y_k` (`Cert`), the
recursion of the proof of Proposition 2.9 read forwards. Two walks from the same point belong to the
same order, and a point carrying a walk of an order of at least two sites is not in `U_p`. Lemma 2.2
enters as the hypothesis `LemSites`.
-/

namespace D4Packing.Voronoi

open MeasureTheory Metric Set Real D4Packing.CellBounds D4Packing.PackingBounds

variable {X : Set E4}

theorem pre_succ {k : ℕ} {x : Fin (k + 1) → E4} {i : ℕ} (hi : i < k) :
    pre x (i + 1) = insert (x ⟨i + 1, by omega⟩) (pre x i) := by
  ext y
  constructor
  · rintro ⟨j, hj, rfl⟩
    rcases Nat.lt_or_ge (j : ℕ) (i + 1) with h | h
    · exact Or.inr ⟨j, by omega, rfl⟩
    · left
      have : j = ⟨i + 1, by omega⟩ := Fin.ext (by show (j : ℕ) = i + 1; omega)
      rw [this]
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨⟨i + 1, by omega⟩, le_rfl, rfl⟩
    · exact ⟨j, by omega, rfl⟩

theorem not_mem_pre {k : ℕ} {x : Fin (k + 1) → E4} (hinj : Function.Injective x) {i : ℕ}
    (hi : i < k) : x ⟨i + 1, by omega⟩ ∉ pre x i := by
  rintro ⟨j, hj, h⟩
  have := congrArg Fin.val (hinj h)
  simp only at this
  omega

theorem sq_eq_of_cells {v t p : E4} (ht : t ∈ X) (hp : p ∈ X) (h1 : v ∈ voronoiCell X t)
    (h2 : v ∈ voronoiCell X p) : ‖v - t‖ ^ 2 = ‖v - p‖ ^ 2 :=
  le_antisymm ((mem_voronoiCell_iff_sq.1 h1) p hp) ((mem_voronoiCell_iff_sq.1 h2) t ht)

/-- On the ray from the circumcenter of a set `T` with `Good X T` through a point `v` of the
bisector of `p ∈ T` and a site `z ∉ T`, no point beyond `v` lies in the cell of `p`. -/
theorem not_beyond {T : Set E4} (G : Good X T) {p : E4} (hp : p ∈ T) {z : E4} (hz : z ∈ X)
    (hzT : z ∉ T) {v : E4} (hvz : ‖v - z‖ ^ 2 = ‖v - p‖ ^ 2) {r : ℝ}
    (hv' : cc T + r • (v - cc T) ∈ voronoiCell X p) : r ≤ 1 := by
  have h1 := sq_sub_line (cc T) (v - cc T) z p 1
  have h2 := sq_sub_line (cc T) (v - cc T) z p r
  have e : cc T + (1 : ℝ) • (v - cc T) = v := by rw [one_smul]; abel
  rw [e] at h1
  have h3 := (mem_voronoiCell_iff_sq.1 hv') z hz
  have h4 := G.far z hz hzT
  have h5 := G.circ.2 p hp
  rw [norm_sub_rev] at h4 h5
  have hg0 : 0 < ‖cc T - z‖ ^ 2 - ‖cc T - p‖ ^ 2 := by linarith
  have hA : 2 * inner ℝ (v - cc T) (z - p) = ‖cc T - z‖ ^ 2 - ‖cc T - p‖ ^ 2 := by linarith
  by_contra hr
  have h6 := mul_pos (sub_pos.2 (not_le.1 hr)) hg0
  have h7 : 2 * r * inner ℝ (v - cc T) (z - p) = r * (‖cc T - z‖ ^ 2 - ‖cc T - p‖ ^ 2) := by
    rw [← hA]; ring
  linarith

/-- The walk carried by a point `Y 0` of a flag of the order `x` with apex `a`: `Y i` lies in the
cells of `x₀, …, x_i`, is strictly closer to them than to every other site and at distance less
than `√2` from them (for `i ≥ 1`), and lies on the ray from the circumcenter `q_i` through
`Y (i + 1)`, the last one on the ray from `q_k` through the apex. -/
structure Cert (X : Set E4) {k : ℕ} (x : Fin (k + 1) → E4) (a : E4) (Y : ℕ → E4) : Prop where
  /-- `Y i` lies in the cells of `x₀, …, x_i`. -/
  cell : ∀ i, i ≤ k → ∀ t ∈ pre x i, Y i ∈ voronoiCell X t
  /-- `Y i` lies on the open ray from `q_i` through `Y (i + 1)`. -/
  step : ∀ i, i < k → ∃ θ : ℝ, 0 < θ ∧ Y i = cc (pre x i) + θ • (Y (i + 1) - cc (pre x i))
  /-- For `i ≥ 1`, `Y i` is strictly closer to `x₀, …, x_i` than to every other site. -/
  strict : ∀ i, 1 ≤ i → i ≤ k → ∀ z ∈ X, z ∉ pre x i → ‖Y i - x 0‖ ^ 2 < ‖Y i - z‖ ^ 2
  /-- For `i ≥ 1`, `Y i` is at squared distance less than `2` from `x₀`. -/
  lt2 : ∀ i, 1 ≤ i → i ≤ k → ‖Y i - x 0‖ ^ 2 < 2
  /-- For `k < 4`, `Y k` lies on the open ray from `q_k` through the apex `a`. -/
  last : k < 4 → ∃ θ : ℝ, 0 < θ ∧ Y k = cc (pre x k) + θ • (a - cc (pre x k))

section Uniq

variable (hsites : LemSites) (hX : PackingSet X) {k k' : ℕ} {x : Fin (k + 1) → E4}
  {x' : Fin (k' + 1) → E4} (hc : Chain X x) (hc' : Chain X x') (h0 : x 0 = x' 0) {a a' : E4}
  {Y Y' : ℕ → E4} (C : Cert X x a Y) (C' : Cert X x' a' Y') (hY : Y 0 = Y' 0)
include hsites hX hc hc' h0 C C' hY

/-- Two walks from the same point agree as far as both go. -/
theorem cert_agree : ∀ i, i ≤ k → i ≤ k' → pre x i = pre x' i ∧ Y i = Y' i := by
  intro i
  induction i with
  | zero =>
    intro _ _
    exact ⟨by rw [pre_zero, pre_zero, h0], hY⟩
  | succ i ih =>
    intro hi hi'
    obtain ⟨hT, hw⟩ := ih (by omega) (by omega)
    have G := hc.good hsites hX i
    obtain ⟨θ, hθ, hs⟩ := C.step i (by omega)
    obtain ⟨θ', hθ', hs'⟩ := C'.step i (by omega)
    rw [← hT, ← hw, hs] at hs'
    have hd : θ • (Y (i + 1) - cc (pre x i)) = θ' • (Y' (i + 1) - cc (pre x i)) :=
      add_left_cancel hs'
    have hv' : Y' (i + 1) = cc (pre x i) + (θ / θ') • (Y (i + 1) - cc (pre x i)) := by
      have : Y' (i + 1) - cc (pre x i) = (θ / θ') • (Y (i + 1) - cc (pre x i)) := by
        rw [div_eq_inv_mul, ← smul_smul, hd, smul_smul, inv_mul_cancel₀ hθ'.ne', one_smul]
      rw [← this]
      abel
    have hv : Y (i + 1) = cc (pre x i) + (θ' / θ) • (Y' (i + 1) - cc (pre x i)) := by
      have : Y (i + 1) - cc (pre x i) = (θ' / θ) • (Y' (i + 1) - cc (pre x i)) := by
        rw [div_eq_inv_mul, ← smul_smul, ← hd, smul_smul, inv_mul_cancel₀ hθ.ne', one_smul]
      rw [← this]
      abel
    have hzT : x ⟨i + 1, by omega⟩ ∉ pre x i := not_mem_pre hc.inj (by omega)
    have hz'T : x' ⟨i + 1, by omega⟩ ∉ pre x i := by
      rw [hT]
      exact not_mem_pre hc'.inj (by omega)
    have hvp : Y (i + 1) ∈ voronoiCell X (x 0) := C.cell (i + 1) hi _ (zero_mem_pre _)
    have hvz : Y (i + 1) ∈ voronoiCell X (x ⟨i + 1, by omega⟩) :=
      C.cell (i + 1) hi _ ⟨⟨i + 1, by omega⟩, le_rfl, rfl⟩
    have hv'p : Y' (i + 1) ∈ voronoiCell X (x 0) := by
      rw [h0]
      exact C'.cell (i + 1) hi' _ (zero_mem_pre _)
    have hv'z : Y' (i + 1) ∈ voronoiCell X (x' ⟨i + 1, by omega⟩) :=
      C'.cell (i + 1) hi' _ ⟨⟨i + 1, by omega⟩, le_rfl, rfl⟩
    have e1 := sq_eq_of_cells (hc.mem _) (hc.mem 0) hvz hvp
    have e2 := sq_eq_of_cells (hc'.mem _) (hc.mem 0) hv'z hv'p
    have r1 : θ / θ' ≤ 1 :=
      not_beyond G (zero_mem_pre i) (hc.mem _) hzT e1 (by rw [← hv']; exact hv'p)
    have r2 : θ' / θ ≤ 1 :=
      not_beyond G (zero_mem_pre i) (hc'.mem _) hz'T e2 (by rw [← hv]; exact hvp)
    have hθθ : θ = θ' := le_antisymm ((div_le_one hθ').1 r1) ((div_le_one hθ).1 r2)
    have hvv : Y (i + 1) = Y' (i + 1) := by
      rw [hv', hθθ, div_self hθ'.ne', one_smul]
      abel
    refine ⟨?_, hvv⟩
    have hzz : x' ⟨i + 1, by omega⟩ = x ⟨i + 1, by omega⟩ := by
      by_contra hne
      have h1 : x' ⟨i + 1, by omega⟩ ∉ pre x (i + 1) := by
        rw [pre_succ (by omega)]
        rintro (h | h)
        · exact hne h
        · exact hz'T h
      have h2 := C.strict (i + 1) (by omega) hi _ (hc'.mem _) h1
      rw [hvv] at h2
      linarith
    rw [pre_succ (by omega), pre_succ (by omega), hzz, hT]

omit hc' in
omit hY in
/-- A walk that ends at an apex cannot be continued by another walk from the same point. -/
theorem cert_not_shorter (hk' : k' ≤ 4) (hinj' : Function.Injective x') (hmem' : ∀ j, x' j ∈ X)
    (hagree : pre x k = pre x' k ∧ Y k = Y' k)
    (ha : IsApexPt x a) (hacell : a ∈ voronoiCell X (x 0)) : ¬ k < k' := by
  intro hkk
  obtain ⟨hT, hw⟩ := hagree
  have G := hc.good hsites hX k
  obtain ⟨θ, hθ, hs⟩ := C.last (by omega)
  obtain ⟨θ', hθ', hs'⟩ := C'.step k hkk
  rw [← hT, ← hw, hs] at hs'
  have hd := add_left_cancel hs'
  have hav : a = cc (pre x k) + (θ' / θ) • (Y' (k + 1) - cc (pre x k)) := by
    have : a - cc (pre x k) = (θ' / θ) • (Y' (k + 1) - cc (pre x k)) := by
      rw [div_eq_inv_mul, ← smul_smul, ← hd, smul_smul, inv_mul_cancel₀ hθ.ne', one_smul]
    rw [← this]
    abel
  have hz'T : x' ⟨k + 1, by omega⟩ ∉ pre x k := by
    rw [hT]
    exact not_mem_pre hinj' hkk
  have hv'p : Y' (k + 1) ∈ voronoiCell X (x 0) := by
    rw [h0]
    exact C'.cell (k + 1) hkk _ (zero_mem_pre _)
  have hv'z : Y' (k + 1) ∈ voronoiCell X (x' ⟨k + 1, by omega⟩) :=
    C'.cell (k + 1) hkk _ ⟨⟨k + 1, by omega⟩, le_rfl, rfl⟩
  have e2 := sq_eq_of_cells (hmem' _) (hc.mem 0) hv'z hv'p
  have hr : θ' / θ ≤ 1 :=
    not_beyond G (zero_mem_pre k) (hmem' _) hz'T e2 (by rw [← hav]; exact hacell)
  have hr0 : 0 < θ' / θ := div_pos hθ' hθ
  have hpa := G.circ.pythag (a := a) (sa := 2)
    (fun y hy => by obtain ⟨j, -, rfl⟩ := hy; exact ha j) ⟨x 0, zero_mem_pre k⟩
  have hpv := G.circ.pythag (a := Y' (k + 1)) (sa := ‖Y' (k + 1) - x 0‖ ^ 2)
    (by
      intro y hy
      have hy' : y ∈ pre x' (k + 1) := pre_mono (Nat.le_succ k) (by rw [← hT]; exact hy)
      have hyX : y ∈ X := by obtain ⟨j, -, rfl⟩ := hy; exact hc.mem j
      rw [norm_sub_rev]
      exact sq_eq_of_cells hyX (hc.mem 0) (C'.cell (k + 1) hkk y hy') hv'p)
    ⟨x 0, zero_mem_pre k⟩
  have hlt := C'.lt2 (k + 1) (by omega) hkk
  rw [← h0] at hlt
  have hnorm : ‖a - cc (pre x k)‖ ^ 2 = (θ' / θ) ^ 2 * ‖Y' (k + 1) - cc (pre x k)‖ ^ 2 := by
    have : a - cc (pre x k) = (θ' / θ) • (Y' (k + 1) - cc (pre x k)) := by
      rw [hav]
      abel
    rw [this, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h3 : (θ' / θ) ^ 2 ≤ 1 := pow_le_one₀ hr0.le hr
  have h4 := mul_le_of_le_one_left (sq_nonneg ‖Y' (k + 1) - cc (pre x k)‖) h3
  linarith

end Uniq

/-- Two walks from the same point, each ending at an apex point in the cell of its first site, have
the same number of sites and the same initial sets. -/
theorem cert_unique (hsites : LemSites) (hX : PackingSet X) {k k' : ℕ} {x : Fin (k + 1) → E4}
    {x' : Fin (k' + 1) → E4} (hc : Chain X x) (hc' : Chain X x') (h0 : x 0 = x' 0) {a a' : E4}
    {Y Y' : ℕ → E4} (C : Cert X x a Y) (C' : Cert X x' a' Y') (hY : Y 0 = Y' 0)
    (ha : k < 4 → IsApexPt x a ∧ a ∈ voronoiCell X (x 0))
    (ha' : k' < 4 → IsApexPt x' a' ∧ a' ∈ voronoiCell X (x' 0)) :
    k = k' ∧ ∀ i, i ≤ k → pre x i = pre x' i := by
  have h4 := hc.le_four hsites hX
  have h4' := hc'.le_four hsites hX
  have hkk : k = k' := by
    rcases lt_trichotomy k k' with h | h | h
    · exact absurd h (cert_not_shorter hsites hX hc h0 C C' h4' hc'.inj hc'.mem
        (cert_agree hsites hX hc hc' h0 C C' hY k le_rfl h.le) (ha (by omega)).1 (ha (by omega)).2)
    · exact h
    · have hag := cert_agree hsites hX hc hc' h0 C C' hY k' h.le le_rfl
      exact absurd h (cert_not_shorter hsites hX hc' h0.symm C' C h4 hc.inj hc.mem
        ⟨hag.1.symm, hag.2.symm⟩ (ha' (by omega)).1 (ha' (by omega)).2)
  exact ⟨hkk, fun i hi => (cert_agree hsites hX hc hc' h0 C C' hY i hi (by omega)).1⟩

/-- Two injective orders with the same initial sets are equal. -/
theorem eq_of_pre_eq {k : ℕ} {x x' : Fin (k + 1) → E4} (hinj : Function.Injective x)
    (h : ∀ i, i ≤ k → pre x i = pre x' i) : x = x' := by
  funext j
  have hj : (j : ℕ) ≤ k := by have := j.2; omega
  have h1 : x j ∈ pre x' j := by
    rw [← h j hj]
    exact ⟨j, le_rfl, rfl⟩
  obtain ⟨l, hl, hl'⟩ := h1
  rcases Nat.lt_or_ge (l : ℕ) j with hlt | hge
  · have h2 : x' l ∈ pre x l := by
      rw [h l (by omega)]
      exact ⟨l, le_rfl, rfl⟩
    obtain ⟨m, hm, hm'⟩ := h2
    have := congrArg Fin.val (hinj (hm'.trans hl'))
    omega
  · have : l = j := Fin.ext (by omega)
    rw [← hl', this]

/-- A point that carries a walk of an order of at least two sites is not in `U_p`. -/
theorem cert_not_Uset (hsites : LemSites) (hX : PackingSet X) {k : ℕ} {x : Fin (k + 1) → E4}
    (hc : Chain X x) (hk : 1 ≤ k) {a : E4} {Y : ℕ → E4} (C : Cert X x a Y) :
    Y 0 ∉ Uset X (x 0) := by
  rintro ⟨u, ⟨hu, hb⟩, t, ⟨ht0, -⟩, hy⟩
  obtain ⟨θ, hθ, hs⟩ := C.step 0 (by omega)
  rw [pre_zero, cc_singleton] at hs
  have G := hc.good hsites hX 0
  rw [pre_zero] at G
  have hzne : x ⟨1, by omega⟩ ∉ ({x 0} : Set E4) := by
    intro h
    have := congrArg Fin.val (hc.inj (mem_singleton_iff.1 h))
    simp at this
  have hv1 : Y 1 ∈ voronoiCell X (x 0) := C.cell 1 hk _ (zero_mem_pre 1)
  have hv2 : Y 1 ∈ voronoiCell X (x ⟨1, by omega⟩) := C.cell 1 hk _ ⟨⟨1, by omega⟩, le_rfl, rfl⟩
  have hvz := sq_eq_of_cells (hc.mem _) (hc.mem 0) hv2 hv1
  have hlt := C.lt2 1 le_rfl hk
  have hd : t • u = θ • (Y 1 - x 0) := add_left_cancel (hy.symm.trans hs)
  have ht : 0 < t := by
    rcases ht0.eq_or_lt with h | h
    · exfalso
      rw [← h, zero_smul] at hd
      have h1 : Y 1 - x 0 = 0 := by
        rcases smul_eq_zero.1 hd.symm with h2 | h2
        · exact absurd h2 hθ.ne'
        · exact h2
      rw [sub_eq_zero.1 h1, sub_self, norm_zero] at hvz
      have h4 : ‖x 0 - x ⟨1, by omega⟩‖ = 0 := by
        have h5 : ‖x 0 - x ⟨1, by omega⟩‖ ^ 2 = 0 := by rw [hvz]; norm_num
        exact pow_eq_zero_iff (by norm_num) |>.1 h5
      exact hzne (mem_singleton_iff.2 (sub_eq_zero.1 (norm_eq_zero.1 h4)).symm)
    · exact h
  have hu' : u = (θ / t) • (Y 1 - x 0) := by
    rw [div_eq_inv_mul, ← smul_smul, ← hd, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  have hb' : x 0 + √2 • u
      = cc ({x 0} : Set E4) + (√2 * θ / t) • (Y 1 - cc ({x 0} : Set E4)) := by
    have e : √2 * (θ / t) = √2 * θ / t := by ring
    rw [cc_singleton, ← e, ← smul_smul, ← hu']
  have hr : √2 * θ / t ≤ 1 :=
    not_beyond G (mem_singleton _) (hc.mem _) hzne hvz (by rw [← hb']; exact hb)
  have hr0 : 0 < √2 * θ / t := by positivity
  have h1 : ‖(x 0 + √2 • u) - x 0‖ ^ 2 = 2 := by
    rw [add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by norm_num)]
  have h2 : ‖(x 0 + √2 • u) - x 0‖ ^ 2 = (√2 * θ / t) ^ 2 * ‖Y 1 - x 0‖ ^ 2 := by
    rw [hb', cc_singleton, add_sub_cancel_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h3 : (√2 * θ / t) ^ 2 ≤ 1 := pow_le_one₀ hr0.le hr
  have h4 := mul_le_of_le_one_left (sq_nonneg ‖Y 1 - x 0‖) h3
  linarith

end D4Packing.Voronoi
