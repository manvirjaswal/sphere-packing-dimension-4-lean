/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Voronoi.SumLocal

/-!
# The volume inequality (1.2), from Lemma 2.2 and Theorem 2.4

Summing the inequality at one site (`local_ineq`) over the sites of a period and using
`Σ_p vol Z_p ≤ V`, it remains to show that the sum of `D h F · m(a)` over the orders `a` that begin
in the period is nonnegative. For each number of sites, a reordering `σ` followed by the translation
by the period lattice that brings the first site of the reordered order back into the period is a
bijection of these orders (`P_rep`), and `D h F · m` is invariant under the translation; so the sum
is unchanged when every order `x` is replaced by `x ∘ σ`. Averaging over one permutation for each
deletion sequence turns the sum into a sum over orders `x` of `m(x)/2` times `orderSum`, which is
nonnegative by Theorem 2.4.
-/

namespace D4Packing.Voronoi

open MeasureTheory Set Metric Real D4Packing.CellBounds Equiv D4Packing.PackingBounds

noncomputable section

/-- The orders of `k + 1` sites whose first site lies in the period. -/
abbrev OrdP (D : PeriodicSet) (k : ℕ) : Type := {x : Fin (k + 1) → E4 // SmallSet D.X x ∧ x 0 ∈ D.P}

theorem ordP_mem {D : PeriodicSet} {k : ℕ} (a : OrdP D k) (i : Fin (k + 1)) :
    a.1 i ∈ ⋃ p ∈ (D.P : Set E4), (D.X ∩ closedBall p 4 : Set E4) := by
  refine mem_iUnion₂.2 ⟨a.1 0, a.2.2, a.2.1.mem i, ?_⟩
  exact mem_closedBall.2 ((dist_lt_two_sqrt_two a.2.1 i 0).le.trans two_sqrt_two_lt_four.le)

theorem finite_OrdP (D : PeriodicSet) (k : ℕ) : Finite (OrdP D k) := by
  have hF : (⋃ p ∈ (D.P : Set E4), (D.X ∩ closedBall p 4 : Set E4)).Finite :=
    D.P.finite_toSet.biUnion fun p _ =>
      finite_inter_closedBall_of_sep (by norm_num : (0 : ℝ) < 2) D.sep p 4
  have : Finite ↥(⋃ p ∈ (D.P : Set E4), (D.X ∩ closedBall p 4 : Set E4)) := hF.to_subtype
  refine Finite.of_injective (fun a : OrdP D k => fun i =>
    (⟨a.1 i, ordP_mem a i⟩ : ↥(⋃ p ∈ (D.P : Set E4), (D.X ∩ closedBall p 4 : Set E4)))) ?_
  intro a b h
  apply Subtype.ext
  funext i
  exact congrArg Subtype.val (congrFun h i)

/-- The orders beginning in the period, grouped by their first site. -/
def ordPMap (D : PeriodicSet) (k : ℕ) : OrdP D k → Σ p : D.P, Ord D.X p k :=
  fun x => ⟨⟨x.1 0, x.2.2⟩, ⟨x.1, x.2.1, rfl⟩⟩

theorem heq_ord {X : Set E4} {p q : E4} {k : ℕ} (h : p = q) (a : Ord X p k) (b : Ord X q k)
    (hab : a.1 = b.1) : HEq a b := by
  subst h
  exact heq_of_eq (Subtype.ext hab)

theorem ordPMap_bijective (D : PeriodicSet) (k : ℕ) : Function.Bijective (ordPMap D k) := by
  constructor
  · intro a b h
    apply Subtype.ext
    exact congrArg (fun y : Σ p : D.P, Ord D.X p k => (y.2.1 : Fin (k + 1) → E4)) h
  · rintro ⟨⟨p, hp⟩, ⟨x, hS, hx⟩⟩
    exact ⟨⟨x, hS, by rw [hx]; exact hp⟩, Sigma.ext (Subtype.ext hx) (heq_ord hx _ _ rfl)⟩

theorem isEmpty_Ord {X : Set E4} {p : E4} {k : ℕ} (hk : 5 ≤ k) : IsEmpty (Ord X p k) :=
  ⟨fun a => by have : k < 5 := ord_lt_five (⟨k, a⟩ : OrdAll X p); omega⟩

/-- The sum over the sites of the period of the sums over the orders beginning there, regrouped by
the number of sites. -/
theorem sum_P_tsum_OrdAll (D : PeriodicSet) :
    ∑ p ∈ D.P, ∑' a : OrdAll D.X p, gW D.X a.2.1 =
      ∑ k ∈ Finset.range 5, ∑' x : OrdP D k, gW D.X x.1 := by
  have h1 : ∀ p ∈ D.P, ∑' a : OrdAll D.X p, gW D.X a.2.1 =
      ∑ k ∈ Finset.range 5, ∑' x : Ord D.X p k, gW D.X x.1 := by
    intro p hp
    haveI := finite_OrdAll D.sep p
    haveI : ∀ k, Finite (Ord D.X p k) := fun k => finite_Ord D.sep p k
    rw [Summable.tsum_sigma' (fun b => Summable.of_finite) Summable.of_finite]
    rw [tsum_eq_sum (s := Finset.range 5)]
    intro b hb
    have : IsEmpty (Ord D.X p b) := isEmpty_Ord (by simp at hb; omega)
    exact tsum_empty
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  haveI : ∀ p : D.P, Finite (Ord D.X p k) := fun p => finite_Ord D.sep p k
  have e := (Equiv.ofBijective _ (ordPMap_bijective D k)).tsum_eq
    (fun y : Σ p : D.P, Ord D.X p k => gW D.X y.2.1)
  rw [show (∑' x : OrdP D k, gW D.X x.1) = ∑' b : (Σ p : D.P, Ord D.X p k), gW D.X b.2.1 from e,
    Summable.tsum_sigma' (fun b => Summable.of_finite) Summable.of_finite]
  exact (Finset.tsum_subtype D.P (fun p => ∑' x : Ord D.X p k, gW D.X x.1)).symm

/-- Translation by a vector of the period lattice preserves the packing set. -/
theorem mem_iff_add_lattice (D : PeriodicSet) {c : E4} (hc : c ∈ D.Λ) (w : E4) :
    c + w ∈ D.X ↔ w ∈ D.X := by
  constructor
  · intro h
    have := D.inv _ h (-c) (D.Λ.neg_mem hc)
    rwa [add_comm c w, add_neg_cancel_right] at this
  · intro h
    rw [add_comm]
    exact D.inv w h c hc

/-- Reordering followed by translation into the period does not change the sum. -/
theorem sum_comp_perm (hsites : LemSites) (D : PeriodicSet) {k : ℕ} [Fintype (OrdP D k)]
    (σ : Perm (Fin (k + 1))) :
    ∑ x : OrdP D k, gW D.X (x.1 ∘ σ) = ∑ x : OrdP D k, gW D.X x.1 := by
  have hex : ∀ x : OrdP D k, ∃ r, r ∈ D.P ∧ x.1 (σ 0) - r ∈ D.Λ :=
    fun x => (D.P_rep _ (x.2.1.mem (σ 0))).exists
  choose r hr using hex
  set c : OrdP D k → E4 := fun x => r x - x.1 (σ 0) with hcdef
  have hcΛ : ∀ x, c x ∈ D.Λ := by
    intro x
    have := D.Λ.neg_mem (hr x).2
    rwa [neg_sub] at this
  have hXc : ∀ x w, c x + w ∈ D.X ↔ w ∈ D.X := fun x w => mem_iff_add_lattice D (hcΛ x) w
  let T : OrdP D k → OrdP D k := fun x =>
    ⟨fun i => c x + x.1 (σ i), SmallSet.vadd' (SmallSet.perm' x.2.1 σ) (hXc x),
      by simp only [hcdef, sub_add_cancel]; exact (hr x).1⟩
  have hinj : Function.Injective T := by
    intro x y h
    have h' : ∀ i, c x + x.1 (σ i) = c y + y.1 (σ i) := fun i => congrFun (congrArg Subtype.val h) i
    have h0 : c x + x.1 0 = c y + y.1 0 := by
      have := h' (σ.symm 0)
      rwa [apply_symm_apply] at this
    have hd : x.1 0 - y.1 0 ∈ D.Λ := by
      have e : x.1 0 - y.1 0 = c y - c x := by
        rw [sub_eq_sub_iff_add_eq_add, add_comm (x.1 0)]
        exact h0
      rw [e]
      exact D.Λ.sub_mem (hcΛ y) (hcΛ x)
    have hxy : x.1 0 = y.1 0 :=
      (D.P_rep _ (x.2.1.mem 0)).unique ⟨x.2.2, by rw [sub_self]; exact D.Λ.zero_mem⟩ ⟨y.2.2, hd⟩
    have hc : c x = c y := by rw [hxy] at h0; exact add_right_cancel h0
    apply Subtype.ext
    funext j
    have := h' (σ.symm j)
    rw [apply_symm_apply, hc] at this
    exact add_left_cancel this
  have hbij : Function.Bijective T := Finite.injective_iff_bijective.1 hinj
  rw [← hbij.sum_comp (fun x => gW D.X x.1)]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact (gW_vadd hsites (SmallSet.perm' x.2.1 σ) (hXc x)).symm

/-- The sum of `D h F · m` over the orders of `k + 1` sites that begin in the period is
nonnegative, by Theorem 2.4 averaged over reorderings. -/
theorem tsum_OrdP_nonneg (hsites : LemSites) (h24 : ThmFlags) (D : PeriodicSet) (k : ℕ) :
    0 ≤ ∑' x : OrdP D k, gW D.X x.1 := by
  by_cases hk : 1 ≤ k ∧ k ≤ 4
  swap
  · have : IsEmpty (OrdP D k) := ⟨fun a => hk ⟨k_ge_one a.2.1, by
      have := a.2.1.card5
      simp only [Fintype.card_fin] at this
      omega⟩⟩
    rw [tsum_empty]
  obtain ⟨hk1, hk4⟩ := hk
  haveI := finite_OrdP D k
  haveI := Fintype.ofFinite (OrdP D k)
  rw [tsum_fintype]
  obtain ⟨ι', _, hne, τ, hτ⟩ := exists_perm_family hsites hk1 hk4
  have hpos : (0 : ℝ) < Fintype.card ι' := by exact_mod_cast Fintype.card_pos
  have havg : (Fintype.card ι' : ℝ) * ∑ x : OrdP D k, gW D.X x.1 =
      ∑ x : OrdP D k, ∑ t, gW D.X (x.1 ∘ τ t) := by
    rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun t _ => (sum_comp_perm hsites D (τ t)).symm
  have hterm : ∀ x : OrdP D k, 0 ≤ ∑ t, gW D.X (x.1 ∘ τ t) := by
    intro x
    have e : ∀ t, gW D.X (x.1 ∘ τ t) = Dfun k (sI (x.1 ∘ τ t) 1) (sI (x.1 ∘ τ t) 2)
        (sI (x.1 ∘ τ t) 3) (sI (x.1 ∘ τ t) 4) * √(sI (x.1 ∘ τ t) 1) *
        Fs (sI (x.1 ∘ τ t) 1) (sI (x.1 ∘ τ t) 2) (sI (x.1 ∘ τ t) 3) (sI (x.1 ∘ τ t) 4) *
        mW D.X x.1 := by
      intro t
      unfold gW
      rw [mW_perm hsites D x.2.1 (τ t)]
    rw [Finset.sum_congr rfl fun t _ => e t, ← Finset.sum_mul]
    have h2 := h24 (Fin (k + 1)) D.X x.1 x.2.1
    simp only [Fintype.card_fin, Nat.add_sub_cancel] at h2
    rw [hτ D.X x.1 x.2.1, ← Finset.mul_sum] at h2
    beta_reduce at h2
    have h3 := (mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < 2)).1 h2
    exact mul_nonneg h3 (mW_nonneg x.2.1)
  have hS := Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => hterm x
  rw [← havg] at hS
  by_contra hneg
  push_neg at hneg
  nlinarith

/-- **(1.2)** for periodic packing sets, from Lemma 2.2 and Theorem 2.4: the statement `EqVolume`
holds. -/
theorem summation (hsites : LemSites) (h24 : ThmFlags) : EqVolume := by
  intro D
  have hloc : ∀ p ∈ D.P, Acst - (Acst - 8) / 24 * Wcount D.X p +
      (∑' a : OrdAll D.X p, gW D.X a.2.1) / 24 ≤ volume.real (Zcell D.X p) := by
    intro p hp
    haveI := finite_OrdAll D.sep p
    haveI := Fintype.ofFinite (OrdAll D.X p)
    rw [tsum_fintype]
    exact local_ineq hsites D (D.P_sub p hp)
  have hG : 0 ≤ ∑ p ∈ D.P, ∑' a : OrdAll D.X p, gW D.X a.2.1 := by
    rw [sum_P_tsum_OrdAll]
    exact Finset.sum_nonneg fun k _ => tsum_OrdP_nonneg hsites h24 D k
  have hsum := (Finset.sum_le_sum hloc).trans (sum_volume_Zcell_le D)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_div] at hsum
  unfold Acst at hsum
  have e : (1179 / 100 - 8 : ℝ) / 24 = 379 / 2400 := by norm_num
  rw [e] at hsum
  linarith

/-- **(1.2)** from Lemma 2.2, Lemma 2.3, Proposition 2.9 and Theorem 2.4: the statement
`StatedOnly.Summation` holds. (Lemma 2.3 and Proposition 2.9 are proved, so the proof uses only
Lemma 2.2 and Theorem 2.4.) -/
theorem summation_stated : StatedOnly.Summation :=
  fun hsites _ _ h24 => summation hsites h24

end

end D4Packing.Voronoi
