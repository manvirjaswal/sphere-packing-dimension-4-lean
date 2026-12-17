/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib.Analysis.Real.Pi.Bounds
import D4Packing.Voronoi.SumU

/-!
# The volume inequality at one site

For a periodic packing set, a site `p` and Lemma 2.2 (the hypothesis `LemSites`),

  `A − (A − 8)/24 · W(p) + (1/24) Σ_a D h F · m(a) ≤ vol Z_p`,

where `W(p) = Σ_{p' ≠ p} K₁(|p − p'|)` is `Wcount`, the sum runs over the finitely many orders `a`
that begin at `p`, and `m(a)` is the weight `mW` of the order. This is the contribution of `p` in
the proof of (1.2), from Proposition 2.9, Lemma 2.3, the identity (2.2), `vol U_p = 2π² Ω(U_p)`
with `2π² > A`, and `K₁ = 0` beyond `2.64 < 2√2`.
-/

namespace D4Packing.Voronoi

open MeasureTheory Set Metric Real D4Packing.CellBounds Equiv D4Packing.PackingBounds

noncomputable section

variable {X : Set E4}

theorem two_sqrt_two_lt_four : 2 * √2 < 4 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

theorem dist_lt_two_sqrt_two {k : ℕ} {x : Fin (k + 1) → E4} (hS : SmallSet X x) (i j :
    Fin (k + 1)) :
    dist (x i) (x j) < 2 * √2 := by
  obtain ⟨o, r, hr, hd⟩ := hS.small
  calc dist (x i) (x j) ≤ dist (x i) o + dist o (x j) := dist_triangle _ _ _
    _ = 2 * r := by rw [hd i, dist_comm, hd j]; ring
    _ < 2 * √2 := by linarith

theorem ord_mem {p : E4} {k : ℕ} (a : Ord X p k) (i : Fin (k + 1)) :
    a.1 i ∈ (X ∩ closedBall p 4 : Set E4) := by
  refine ⟨a.2.1.mem i, ?_⟩
  have h := dist_lt_two_sqrt_two a.2.1 i 0
  rw [a.2.2] at h
  exact mem_closedBall.2 (h.le.trans two_sqrt_two_lt_four.le)

theorem finite_Ord (hX : PackingSet X) (p : E4) (k : ℕ) : Finite (Ord X p k) := by
  have hF := finite_inter_closedBall_of_sep (by norm_num : (0 : ℝ) < 2) hX p 4
  have : Finite ↥(X ∩ closedBall p 4 : Set E4) := hF.to_subtype
  refine Finite.of_injective
    (fun a : Ord X p k => fun i => (⟨a.1 i, ord_mem a i⟩ : ↥(X ∩ closedBall p 4 : Set E4))) ?_
  intro a b h
  apply Subtype.ext
  funext i
  exact congrArg Subtype.val (congrFun h i)

theorem ord_lt_five {p : E4} (a : OrdAll X p) : a.1 < 5 := by
  have := a.2.2.1.card5
  simp only [Fintype.card_fin] at this
  omega

theorem finite_OrdAll (hX : PackingSet X) (p : E4) : Finite (OrdAll X p) := by
  have : ∀ k : Fin 5, Finite (Ord X p k) := fun k => finite_Ord hX p k
  refine Finite.of_injective
    (fun a : OrdAll X p => (⟨⟨a.1, ord_lt_five a⟩, a.2⟩ : Σ k : Fin 5, Ord X p k)) ?_
  rintro ⟨k, x⟩ ⟨k', y⟩ h
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
  have hk : k = k' := by simpa using congrArg Fin.val h1
  subst hk
  obtain rfl : x = y := eq_of_heq h2
  rfl

/-- `2 h = |x₀ - x₁|`, with `h² = s₁`. -/
theorem sI_one_eq {k : ℕ} {x : Fin (k + 1) → E4} (hk : 1 ≤ k) :
    sI x 1 = (2⁻¹ * dist (x 0) (x 1)) ^ 2 := by
  unfold sI
  rw [ite_eq_left hk, pre_one x hk, (circ_pair (x 0) (x 1)).cr2_eq (insert_nonempty _ _), ← dist_eq_norm,
    dist_left_midpoint, Real.norm_two]

theorem two_sqrt_sI_one {k : ℕ} {x : Fin (k + 1) → E4} (hk : 1 ≤ k) :
    2 * √(sI x 1) = dist (x 0) (x 1) := by
  rw [sI_one_eq hk, Real.sqrt_sq (by positivity)]
  ring

theorem sI_one_pos {k : ℕ} {x : Fin (k + 1) → E4} (hS : SmallSet X x) (hk :
    1 ≤ k) : 0 < sI x 1 := by
  rw [sI_one_eq hk]
  have h01 : (0 : Fin (k + 1)) ≠ 1 := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  have := hS.packing _ (hS.mem 0) _ (hS.mem 1) (fun h => h01 (hS.inj h))
  have : 0 < 2⁻¹ * dist (x 0) (x 1) := by positivity
  positivity

theorem k_ge_one {k : ℕ} {x : Fin (k + 1) → E4} (hS : SmallSet X x) : 1 ≤ k := by
  have := hS.card2
  simp only [Fintype.card_fin] at this
  omega

/-- Lemma 2.3 applied to the pieces of the orders at `p`: volume, `Ω` and `Θ` of a piece are the
formulas times the weight. -/
theorem piece_formulas (hsites : LemSites) (D : PeriodicSet) {p : E4} (hp : p ∈ D.X) (a :
    OrdAll D.X p) :
    volume.real (piece D.X a.2.1) =
        Vform a.1 (sI a.2.1 1) (sI a.2.1 2) (sI a.2.1 3) (sI a.2.1 4) * mW D.X a.2.1 ∧
      dirFrac p (piece D.X a.2.1) =
        Ωform a.1 (sI a.2.1 1) (sI a.2.1 2) (sI a.2.1 3) (sI a.2.1 4) * mW D.X a.2.1 ∧
      dirFracPerp (a.2.1 1 - p) (midpoint ℝ p (a.2.1 1)) (pieceFace D.X a.2.1) =
        Θform a.1 (sI a.2.1 1) (sI a.2.1 2) (sI a.2.1 3) (sI a.2.1 4) * mW D.X a.2.1 := by
  obtain ⟨k, x, hS, hx0⟩ := a
  subst hx0
  have hk1 := k_ge_one hS
  have hL := lem_flag hsites D.X k x hS
  dsimp only
  by_cases h4 : k = 4
  · obtain ⟨v1, v2, v3⟩ := hL.1 h4
    rw [qI_one x hk1] at v3
    have e1 : piece D.X x = flag x 0 := by unfold piece; rw [ite_eq_left h4]
    have e2 : pieceFace D.X x = flagFace x 0 := by unfold pieceFace; rw [ite_eq_left h4]
    have em : mW D.X x = 1 := by unfold mW; rw [ite_eq_left h4]
    rw [e1, e2, em, mul_one, mul_one, mul_one]
    exact ⟨v1, v2, v3⟩
  · have hk3 : k ≤ 3 := by
      have := hS.card5
      simp only [Fintype.card_fin] at this
      omega
    have hΓm : MeasurableSet (apexDirs D.X x) :=
      ((prop_partition hsites D (x 0) hp).1 ⟨k, x, hS, rfl⟩).2.1
    have hΓ : ∀ e ∈ apexDirs D.X x, IsApexDir x e := fun e he => he.1
    obtain ⟨v1, v2, v3⟩ := hL.2 hk3 _ hΓm hΓ
    rw [qI_one x hk1] at v3
    have e1 : piece D.X x = ⋃ e ∈ apexDirs D.X x, flag x (apex x e) := by
      unfold piece; rw [ite_eq_right h4]
    have e2 : pieceFace D.X x = ⋃ e ∈ apexDirs D.X x, flagFace x (apex x e) := by
      unfold pieceFace; rw [ite_eq_right h4]
    have em : mW D.X x = apexMeas x (apexDirs D.X x) := by unfold mW; rw [ite_eq_right h4]
    rw [e1, e2, em]
    exact ⟨v1, v2, v3⟩

/-- `vol U_p + Σ_a vol(piece a) ≤ vol Z_p` (Proposition 2.9, clauses 1, 2, 4, 5). -/
theorem volume_Zcell_ge (hsites : LemSites) (D : PeriodicSet) {p : E4} (hp : p ∈ D.X)
    [Fintype (OrdAll D.X p)] :
    volume.real (Uset D.X p) + ∑ a : OrdAll D.X p, volume.real (piece D.X a.2.1) ≤
      volume.real (Zcell D.X p) := by
  obtain ⟨c1, c2, -, c4, c5, -, -⟩ := prop_partition hsites D p hp
  have hmeas : ∀ a : OrdAll D.X p, MeasurableSet (piece D.X a.2.1) :=
    fun a => (isCompact_piece D.X a.2.1).isClosed.measurableSet
  have hZfin : volume (Zcell D.X p) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top).ne
  have hsub : Uset D.X p ∪ ⋃ a : OrdAll D.X p, piece D.X a.2.1 ⊆ Zcell D.X p :=
    union_subset c2 (iUnion_subset fun a => (c1 a).1)
  have hdisj : AEDisjoint volume (Uset D.X p) (⋃ a : OrdAll D.X p, piece D.X a.2.1) :=
    AEDisjoint.iUnion_right_iff.2 fun a => c4 a
  have hpw : Pairwise (Function.onFun (AEDisjoint volume) fun a : OrdAll D.X p =>
      piece D.X a.2.1) :=
    fun a b hab => c5 a b hab
  have hU : volume (Uset D.X p ∪ ⋃ a : OrdAll D.X p, piece D.X a.2.1) =
      volume (Uset D.X p) + ∑ a : OrdAll D.X p, volume (piece D.X a.2.1) := by
    rw [measure_union₀ (MeasurableSet.iUnion hmeas).nullMeasurableSet hdisj,
      measure_iUnion₀ hpw (fun a => (hmeas a).nullMeasurableSet), tsum_fintype]
  have hle := measure_mono (μ := volume) hsub
  rw [hU] at hle
  have hUfin : volume (Uset D.X p) ≠ ⊤ := ((measure_mono c2).trans_lt hZfin.lt_top).ne
  have hpfin : ∀ a : OrdAll D.X p, volume (piece D.X a.2.1) ≠ ⊤ :=
    fun a => ((measure_mono (c1 a).1).trans_lt hZfin.lt_top).ne
  simp only [measureReal_def]
  rw [← ENNReal.toReal_sum (fun a _ => hpfin a),
    ← ENNReal.toReal_add hUfin (ENNReal.sum_ne_top.2 fun a _ => hpfin a)]
  exact ENNReal.toReal_mono hZfin hle

/-- `W(p) = Σ_a K₁(|p - a₁|) Θ(a)` (Proposition 2.9, clause 7, and `K₁ = 0` beyond `2.64`). -/
theorem wcount_eq (hsites : LemSites) (D : PeriodicSet) {p : E4} (hp : p ∈ D.X) [Fintype
    (OrdAll D.X p)] :
    Wcount D.X p = ∑ a : OrdAll D.X p, K1 (dist p (a.2.1 1)) *
      dirFracPerp (a.2.1 1 - p) (midpoint ℝ p (a.2.1 1)) (pieceFace D.X a.2.1) := by
  classical
  obtain ⟨-, -, -, -, -, -, c7⟩ := prop_partition hsites D p hp
  have hf : ∀ a : OrdAll D.X p, a.2.1 1 ∈ D.X ∧ a.2.1 1 ≠ p ∧ dist p (a.2.1 1) < 2 * √2 := by
    rintro ⟨k, x, hS, hx0⟩
    have hk1 := k_ge_one hS
    have h01 : (0 : Fin (k + 1)) ≠ 1 := by
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    refine ⟨hS.mem 1, fun h => h01 (hS.inj (h.trans hx0.symm).symm), ?_⟩
    have h := dist_lt_two_sqrt_two hS 0 1
    rw [hx0] at h
    exact h
  set T : Finset E4 := Finset.univ.image fun a : OrdAll D.X p => a.2.1 1 with hT
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := T) (g := fun a => a.2.1 1)
    (fun a _ => Finset.mem_image_of_mem _ (Finset.mem_univ a))]
  have hfib : ∀ y ∈ T, ∑ a ∈ Finset.univ.filter (fun a : OrdAll D.X p => a.2.1 1 = y),
      K1 (dist p (a.2.1 1)) * dirFracPerp (a.2.1 1 - p) (midpoint ℝ p
          (a.2.1 1)) (pieceFace D.X a.2.1)
        = K1 (dist p y) := by
    intro y hy
    obtain ⟨a0, -, rfl⟩ := Finset.mem_image.1 hy
    have h7 := c7 (a0.2.1 1) (hf a0).1 (hf a0).2.1 (hf a0).2.2
    rw [tsum_fintype] at h7
    have e1 : ∑ a ∈ Finset.univ.filter (fun a : OrdAll D.X p => a.2.1 1 = a0.2.1 1),
        K1 (dist p (a.2.1 1)) * dirFracPerp (a.2.1 1 - p) (midpoint ℝ p (a.2.1 1))
          (pieceFace D.X a.2.1) =
        ∑ a : {a : OrdAll D.X p // a.2.1 1 = a0.2.1 1},
          K1 (dist p (a.1.2.1 1)) * dirFracPerp (a.1.2.1 1 - p) (midpoint ℝ p (a.1.2.1 1))
            (pieceFace D.X a.1.2.1) :=
      Finset.sum_subtype _ (fun a => by simp) _
    rw [e1, ← mul_one (K1 (dist p (a0.2.1 1))), ← h7, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [a.2]
  rw [Finset.sum_congr rfl hfib]
  unfold Wcount
  rw [tsum_subtype (D.X \ {p}) (fun y => K1 (dist p y)), tsum_eq_sum (s := T)]
  · refine Finset.sum_congr rfl fun y hy => ?_
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hy
    rw [indicator_of_mem (show a.2.1 1 ∈ D.X \ {p} from ⟨(hf a).1, (hf a).2.1⟩)]
  · intro y hy
    by_cases hyX : y ∈ D.X \ {p}
    · rw [indicator_of_mem hyX]
      by_contra hK
      have hlt : dist p y < 2.64 := by
        by_contra hge
        exact hK (K1_eq_zero_of_ge (not_lt.1 hge))
      have hd : dist p y < 2 * √2 := by
        have : (2.64 : ℝ) < 2 * √2 := by
          nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
        linarith
      have hne : y ≠ p := fun h => hyX.2 (mem_singleton_iff.2 h)
      have hS2 := Chain.smallSet hsites D.sep (chain_pr2 D.sep hp hyX.1 hne hd) (le_refl 1)
      exact hy (Finset.mem_image.2 ⟨(⟨1, pr2 p y, hS2, rfl⟩ : OrdAll D.X p), Finset.mem_univ _,
          rfl⟩)
    · exact indicator_of_notMem hyX _

/-- (2.2) at one order: `Ξ m - A Ω m + (A - 8)/24 · K₁(|x₀ - x₁|) Θ m = D h F m / 24`. -/
theorem flag_identity {k : ℕ} {x : Fin (k + 1) → E4} (hS : SmallSet X x) :
    Vform k (sI x 1) (sI x 2) (sI x 3) (sI x 4) * mW X x -
        Acst * (Ωform k (sI x 1) (sI x 2) (sI x 3) (sI x 4) * mW X x) +
        (Acst - 8) / 24 * (K1 (dist (x 0) (x 1)) *
            (Θform k (sI x 1) (sI x 2) (sI x 3) (sI x 4) * mW X x))
      = gW X x / 24 := by
  rw [← two_sqrt_sI_one (k_ge_one hS)]
  have h := flagscore k (sI x 1) (sI x 2) (sI x 3) (sI x 4) (sI_one_pos hS (k_ge_one hS))
  unfold gW
  linear_combination mW X x * h

/-- The volume inequality at one site `p`, the sum running over the orders `a` that begin at `p`:
`A − (A − 8)/24 · W(p) + (1/24) Σ_a D h F · m(a) ≤ vol Z_p`. -/
theorem local_ineq (hsites : LemSites) (D : PeriodicSet) {p : E4} (hp : p ∈ D.X) [Fintype
    (OrdAll D.X p)] :
    Acst - (Acst - 8) / 24 * Wcount D.X p + (∑ a : OrdAll D.X p, gW D.X a.2.1) / 24 ≤
      volume.real (Zcell D.X p) := by
  obtain ⟨-, -, -, -, -, c6, -⟩ := prop_partition hsites D p hp
  rw [tsum_fintype] at c6
  have hZ := volume_Zcell_ge hsites D hp
  have hW := wcount_eq hsites D hp
  have hU := volume_Uset D.X p
  have hUnn : 0 ≤ dirFrac p (Uset D.X p) := div_nonneg measureReal_nonneg measureReal_nonneg
  have hpi : Acst < 2 * π ^ 2 := by
    unfold Acst
    nlinarith [Real.pi_gt_three]
  have key : ∀ a : OrdAll D.X p, gW D.X a.2.1 / 24 = volume.real (piece D.X a.2.1) -
      Acst * dirFrac p (piece D.X a.2.1) + (Acst - 8) / 24 * (K1 (dist p (a.2.1 1)) *
        dirFracPerp (a.2.1 1 - p) (midpoint ℝ p (a.2.1 1)) (pieceFace D.X a.2.1)) := by
    intro a
    obtain ⟨v1, v2, v3⟩ := piece_formulas hsites D hp a
    rw [v1, v2, v3]
    obtain ⟨k, x, hS, hx0⟩ := a
    have h := (flag_identity (X := D.X) hS).symm
    rw [hx0] at h
    exact h
  have hsum : (∑ a : OrdAll D.X p, gW D.X a.2.1) / 24 =
      (∑ a : OrdAll D.X p, volume.real (piece D.X a.2.1)) -
        Acst * (∑ a : OrdAll D.X p, dirFrac p (piece D.X a.2.1)) +
        (Acst - 8) / 24 * (∑ a : OrdAll D.X p, K1 (dist p (a.2.1 1)) *
          dirFracPerp (a.2.1 1 - p) (midpoint ℝ p (a.2.1 1)) (pieceFace D.X a.2.1)) := by
    rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => key a
  have c6' : Acst * dirFrac p (Uset D.X p) +
      Acst * (∑ a : OrdAll D.X p, dirFrac p (piece D.X a.2.1)) = Acst := by
    rw [← mul_add, c6, mul_one]
  have hfac : 0 ≤ (2 * π ^ 2 - Acst) * dirFrac p (Uset D.X p) :=
    mul_nonneg (by linarith) hUnn
  rw [hsum, hW]
  nlinarith [hZ, c6', hU, hfac]

end

end D4Packing.Voronoi
