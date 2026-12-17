/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Voronoi.NullPeeling

/-!
# Proposition 2.9, clauses 4 and 5: the flags meet in null sets

Outside a null set that depends only on the order (`Nset`), every point of its flags carries a walk
(`Cert`): points `Y₀ = y, Y₁, …` on the successive rays from the circumcenters `q_i` along which the
proof of Proposition 2.9 reaches it. A walk determines the order, so the flags of two different
orders that begin at `p` meet in a null set (clause 5 of `StatedOnly.PropPartition`), and `U_p`
meets the flags of an order in a null set (clause 4). Lemma 2.2 enters as the hypothesis `LemSites`.
-/

namespace D4Packing.Voronoi

open MeasureTheory Metric Set Real D4Packing.CellBounds D4Packing.PackingBounds

variable {X : Set E4} {k : ℕ} {x : Fin (k + 1) → E4}

theorem hypNormal_eq {i : ℕ} (hi : i + 2 ≤ k) (a a' : E4) : hypNormal x a i = hypNormal x a' i := by
  unfold hypNormal
  rw [qI_eq (show i ≤ k by omega) a a', qI_eq (show i + 1 ≤ k by omega) a a', qI_eq hi a a']

theorem exists_apexPt (hsites : LemSites) (hX : PackingSet X) (hc : Chain X x) :
    ∃ a : E4, k < 4 → IsApexPt x a := by
  by_cases h : k < 4
  · obtain ⟨u, hu1, hu2⟩ := exists_unit_orth x (by omega)
    exact ⟨apex x u, fun _ =>
        isApexPt_apex hsites hX hc ⟨hu1, by rw [direction_affineSpan]; exact hu2⟩⟩
  · exact ⟨0, fun h' => absurd h' h⟩

section ConeMem

variable (hsites : LemSites) (hX : PackingSet X) (hc : Chain X x) {e : E4} (he :
    IsApexDir x e) {a : E4}
  (hae : a = qI x 0 k + √(2 - sI x k) • e) (hapt : IsApexPt x a)
  {Y : ℕ → E4} {θ : ℕ → ℝ} (hY4 : Y 4 = qI x a 4)
  (hstep : ∀ i, i < 4 → 0 ≤ θ i ∧ θ i ≤ 1 ∧ Y i = qI x a i + θ i • (Y (i + 1) - qI x a i))
include hsites hX hc he hae hapt hY4 hstep

theorem cone_inv (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (hθ : θ k = 1) :
    ∀ d, d ≤ k → ∃ Λ : ℝ, 0 ≤ Λ ∧
      inner ℝ (Y (k - d) - qI x a (k - 1)) (qI x a k - qI x a (k - 1))
        = Λ * ‖qI x a k - qI x a (k - 1)‖ ^ 2 ∧
      Pperp x (Y (k - d) - qI x a (k - 1)) = (Λ * √(2 - sI x k)) • e := by
  have hb : qI x a k - qI x a (k - 1) ∈ vectorSpan ℝ (range x) := by
    have h := qI_sub_mem hsites hX hc (a := a) (l := k) (l' := k - 1) (m := k) le_rfl (by omega)
      le_rfl (by omega)
    rwa [pre_self] at h
  intro d
  induction d with
  | zero =>
    intro _
    obtain ⟨-, -, ek⟩ := hstep k (by omega)
    rw [walk_apex hY4 hstep (by omega) (k + 1) (by omega) (by omega), hθ, one_smul] at ek
    have e1 : Y (k - 0) - qI x a (k - 1)
        = (qI x a k - qI x a (k - 1)) + √(2 - sI x k) • e := by
      have h2 : qI x a k + (a - qI x a k) = qI x a k + √(2 - sI x k) • e := by
        rw [qI_eq le_rfl a 0, ← hae]; abel
      rw [Nat.sub_zero, ek, h2]
      abel
    have h0 : inner ℝ e (qI x a k - qI x a (k - 1)) = 0 :=
      he.2 _ (by rw [direction_affineSpan]; exact hb)
    refine ⟨1, zero_le_one, ?_, ?_⟩
    · rw [e1, inner_add_left, real_inner_smul_left, h0, real_inner_self_eq_norm_sq]
      ring
    · rw [e1, map_add, map_smul, Pperp_span hb, Pperp_apex he, zero_add, one_mul]
  | succ d ih =>
    intro hd
    obtain ⟨Λ, hΛ, hi, hP⟩ := ih (by omega)
    obtain ⟨h0, -, ej⟩ := hstep (k - (d + 1)) (by omega)
    rw [show k - (d + 1) + 1 = k - d by omega] at ej
    have hu : qI x a (k - (d + 1)) - qI x a (k - 1) ∈ vectorSpan ℝ (pre x (k - 1)) :=
      qI_sub_mem hsites hX hc (by omega) (by omega) (by omega) le_rfl
    have hin := inner_span_later hsites hX hc (fun _ => hapt) (m := k - 1) (j := k) (by omega)
      (by omega) hu
    have hPu : Pperp x (qI x a (k - (d + 1)) - qI x a (k - 1)) = 0 := by
      refine Pperp_span ?_
      have h := qI_sub_mem hsites hX hc (a := a) (l := k - (d + 1)) (l' := k - 1) (m := k)
          (by omega)
        (by omega) (by omega) (by omega)
      rwa [pre_self] at h
    have e1 : Y (k - (d + 1)) - qI x a (k - 1)
        = (1 - θ (k - (d + 1))) • (qI x a (k - (d + 1)) - qI x a (k - 1))
          + θ (k - (d + 1)) • (Y (k - d) - qI x a (k - 1)) := by
      rw [ej]
      module
    refine ⟨θ (k - (d + 1)) * Λ, mul_nonneg h0 hΛ, ?_, ?_⟩
    · rw [e1, inner_add_left, real_inner_smul_left, real_inner_smul_left, hin, hi]
      ring
    · rw [e1, map_add, map_smul, map_smul, hPu, hP, smul_zero, zero_add, smul_smul, mul_assoc]

/-- If the peeling weight of the last circumcenter is `1`, the point lies in the cone `coneK`. -/
theorem mem_coneK (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (hθ : θ k = 1) : Y 0 ∈ coneK x := by
  obtain ⟨Λ, hΛ, hi, hP⟩ := cone_inv hsites hX hc he hae hapt hY4 hstep hk1 hk3 hθ k le_rfl
  rw [Nat.sub_self] at hi hP
  rw [qI_eq (show k - 1 ≤ k by omega) a 0, qI_eq le_rfl a 0] at hi
  rw [qI_eq (show k - 1 ≤ k by omega) a 0] at hP
  show √(2 - sI x k) * inner ℝ (Y 0 - qI x 0 (k - 1)) (qI x 0 k - qI x 0 (k - 1))
    = ‖qI x 0 k - qI x 0 (k - 1)‖ ^ 2 * ‖Pperp x (Y 0 - qI x 0 (k - 1))‖
  rw [hi, hP, norm_smul, he.1, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hΛ (Real.sqrt_nonneg _))]
  ring

end ConeMem

/-- The null set of an order outside which the points of its flags carry walks. -/
noncomputable def Nset (x : Fin (k + 1) → E4) : Set E4 :=
  (affineSpan ℝ (pre x (min k 3)) : Set E4) ∪
    (⋃ i : ℕ, ⋃ (_ : i + 2 ≤ k), {w | inner ℝ (w - qI x 0 (i + 2)) (hypNormal x 0 i) = 0}) ∪
    coneK x

theorem volume_Nset (hsites : LemSites) (hX : PackingSet X) (hc : Chain X x) (hk : 1 ≤ k) :
    volume (Nset x) = 0 := by
  obtain ⟨a, ha⟩ := exists_apexPt hsites hX hc
  unfold Nset
  refine measure_union_null (measure_union_null (volume_affineSpan_pre x (min_le_right _ _)) ?_)
    (volume_coneK hsites hX hc hk)
  refine measure_iUnion_null fun i => measure_iUnion_null fun hi => ?_
  refine volume_hyperplane _ ?_
  rw [hypNormal_eq hi 0 a]
  exact hypNormal_ne hsites hX hc ha hi

/-- Every point of a flag outside the null set of its order carries a walk. -/
theorem inner_or_null (hsites : LemSites) (hX : PackingSet X) (hc : Chain X x) (hk : 1 ≤ k) {a : E4}
    (hae : k < 4 → ∃ e ∈ apexDirs X x, a = apex x e) {y : E4} (hy : y ∈ flag x a) :
    y ∈ Nset x ∨ ∃ Y : ℕ → E4, Y 0 = y ∧ Cert X x a Y := by
  have hk4 := hc.le_four hsites hX
  have ha : k < 4 → IsApexPt x a := fun h => by
    obtain ⟨e, he, rfl⟩ := hae h
    exact isApexPt_apex hsites hX hc he.1
  have hacell : k < 4 → ∀ t ∈ range x, a ∈ voronoiCell X t := fun h t ht => by
    obtain ⟨e, he, rfl⟩ := hae h
    obtain ⟨j, rfl⟩ := ht
    exact he.2 j
  obtain ⟨Y, θ, hY0, hY4, hstep⟩ := flag_peel x a hy
  by_cases hin : (∀ i, i ≤ k → i < 4 → 0 < θ i) ∧ (∀ i, 1 ≤ i → i ≤ k → i < 4 → θ i < 1)
  · exact Or.inr ⟨Y, hY0, cert_of_inner hsites hX hc ha hacell hY4 hstep hk4 hin.1 hin.2⟩
  · left
    rw [← hY0]
    rw [not_and_or] at hin
    rcases hin with h | h
    · push Not at h
      obtain ⟨i, hik, hi4, hθ⟩ := h
      have hθ0 : θ i = 0 := le_antisymm hθ (hstep i hi4).1
      refine Or.inl (Or.inl ?_)
      refine walk_stop hstep (AffineSubspace.convex _) hi4 hθ0 fun j hj => ?_
      exact qI_mem_affineSpan hsites hX hc (by omega) (le_min (by omega) (by omega))
    · push Not at h
      obtain ⟨i, hi1, hik, hi4, hθ⟩ := h
      have hθ1 : θ i = 1 := le_antisymm (hstep i hi4).2.1 hθ
      rcases Nat.lt_or_ge i k with hlt | hge
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        refine Or.inl (Or.inr (mem_iUnion.2 ⟨i', mem_iUnion.2 ⟨by omega, ?_⟩⟩))
        have hN := walk_skip hY4 hstep
          (convex_hyperplane (qI x a (i' + 2)) (hypNormal x a i')) hi4 hθ1
          (fun j hj hne => vertex_mem_hyp hsites hX hc ha (by omega) hj hne)
        rw [hypNormal_eq (by omega) a 0, qI_eq (show i' + 2 ≤ k by omega) a 0] at hN
        exact hN
      · have hik' : i = k := by omega
        rw [hik'] at hθ1
        obtain ⟨e, he, hae'⟩ := hae (by omega)
        exact Or.inr (mem_coneK hsites hX hc he.1 hae' (ha (by omega)) hY4 hstep (by omega)
          (by omega) hθ1)

/-- A point of the flags of an order that begins at `p` lies in the null set of the order or
carries a walk. -/
theorem piece_inner_or_null (hsites : LemSites) {p : E4} (a : OrdAll X p) {y : E4}
    (hy : y ∈ piece X a.2.1) :
    y ∈ Nset a.2.1 ∨ ∃ (b : E4) (Y : ℕ → E4),
      (a.1 < 4 → IsApexPt a.2.1 b ∧ b ∈ voronoiCell X (a.2.1 0)) ∧ Y 0 = y ∧ Cert X a.2.1 b Y := by
  obtain ⟨k, x, hsm, hx0⟩ := a
  have hX := hsm.packing
  have hc := chain_of_smallSet hsm
  have hk : 1 ≤ k := by
    have := hsm.card2
    simp at this
    omega
  change y ∈ piece X x at hy
  change y ∈ Nset x ∨ ∃ (b : E4) (Y : ℕ → E4),
    (k < 4 → IsApexPt x b ∧ b ∈ voronoiCell X (x 0)) ∧ Y 0 = y ∧ Cert X x b Y
  unfold piece at hy
  split_ifs at hy with h4
  · rcases inner_or_null hsites hX hc hk (a := 0) (fun h =>
      absurd h (by omega)) hy with h | ⟨Y, h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨0, Y, fun h => absurd h (by omega), h1, h2⟩
  · obtain ⟨e, he, hye⟩ := mem_iUnion₂.1 hy
    rcases inner_or_null hsites hX hc hk (a := apex x e) (fun _ => ⟨e, he, rfl⟩) hye with
      h | ⟨Y, h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨apex x e, Y, fun _ => ⟨isApexPt_apex hsites hX hc he.1, he.2 0⟩, h1, h2⟩

theorem volume_Nset_ord (hsites : LemSites) {p : E4} (a : OrdAll X p) : volume
    (Nset a.2.1) = 0 := by
  obtain ⟨k, x, hsm, hx0⟩ := a
  have hk : 1 ≤ k := by
    have := hsm.card2
    simp at this
    omega
  exact volume_Nset hsites hsm.packing (chain_of_smallSet hsm) hk

/-- Part of **Proposition 2.9** (clause 5 of `StatedOnly.PropPartition`), from Lemma 2.2: the flags
of two different orders that begin at `p` meet in a null set. -/
theorem volume_piece_inter_piece (hsites : LemSites) {p : E4} (a b : OrdAll X p) (hab : a ≠ b) :
    volume (piece X a.2.1 ∩ piece X b.2.1) = 0 := by
  refine measure_mono_null ?_
      (measure_union_null (volume_Nset_ord hsites a) (volume_Nset_ord hsites b))
  rintro y ⟨hya, hyb⟩
  rcases piece_inner_or_null hsites a hya with h | ⟨a1, Y, hA, hY0, C⟩
  · exact Or.inl h
  rcases piece_inner_or_null hsites b hyb with h | ⟨b1, Y', hB, hY0', C'⟩
  · exact Or.inr h
  exfalso
  apply hab
  obtain ⟨k, x, hsm, hx0⟩ := a
  obtain ⟨k', x', hsm', hx0'⟩ := b
  have hc := chain_of_smallSet hsm
  have hc' := chain_of_smallSet hsm'
  obtain ⟨hkk, hpre⟩ := cert_unique hsites hsm.packing hc hc' (hx0.trans hx0'.symm) C C'
    (hY0.trans hY0'.symm) hA hB
  subst hkk
  have hxx : x = x' := eq_of_pre_eq hc.inj hpre
  subst hxx
  rfl

/-- Part of **Proposition 2.9** (clause 4 of `StatedOnly.PropPartition`), from Lemma 2.2: `U_p`
meets the flags of an order that begins at `p` in a null set. -/
theorem volume_Uset_inter_piece (hsites : LemSites) {p : E4} (a : OrdAll X p) :
    volume (Uset X p ∩ piece X a.2.1) = 0 := by
  refine measure_mono_null ?_ (volume_Nset_ord hsites a)
  rintro y ⟨hyU, hya⟩
  rcases piece_inner_or_null hsites a hya with h | ⟨a1, Y, hA, hY0, C⟩
  · exact h
  · exfalso
    obtain ⟨k, x, hsm, hx0⟩ := a
    have hk : 1 ≤ k := by
      have := hsm.card2
      simp at this
      omega
    have h := cert_not_Uset hsites hsm.packing (chain_of_smallSet hsm) hk C
    rw [hY0, hx0] at h
    exact h hyU

end D4Packing.Voronoi
