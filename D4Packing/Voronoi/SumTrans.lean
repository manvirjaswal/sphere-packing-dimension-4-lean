/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Voronoi.SumBridge
import D4Packing.Voronoi.FlagTheorem
import D4Packing.Voronoi.PartitionTheorem

/-!
# The numbers of an order under translations and reorderings

For an order `x` of sites on a small sphere and a vector `c` with `c + X = X`, the squared
circumradii `sI`, the apex directions and their measure are the same for `x` and for `c + x`, by
Lemma 2.2 (the hypothesis `LemSites`). The measure of a set of apex directions depends only on the
set of sites, so it is the same for `x ∘ σ`. The weight of an order is `mW X x`, which is `1` for
five sites and `apexMeas x (apexDirs X x)` otherwise, and `gW X x = D h F · mW X x` with `D h F`
as in Theorem 2.4; both are invariant under translations by `c`.
-/

open scoped Pointwise

namespace D4Packing.Voronoi

open MeasureTheory Set Metric Real D4Packing.CellBounds Equiv D4Packing.PackingBounds

noncomputable section

theorem Circ.vadd {T : Set E4} {q : E4} {s : ℝ} (h : Circ T q s) (c : E4) :
    Circ (c +ᵥ T) (c + q) s := by
  refine ⟨?_, ?_⟩
  · rw [← AffineSubspace.pointwise_vadd_span]
    exact AffineSubspace.vadd_mem_pointwise_vadd_iff.2 h.1
  · rintro _ ⟨y, hy, rfl⟩
    show ‖c + y - (c + q)‖ ^ 2 = s
    rw [add_sub_add_left_eq_sub]
    exact h.2 y hy

theorem pre_vadd {k : ℕ} (x : Fin (k + 1) → E4) (c : E4) (m : ℕ) :
    pre (fun i => c + x i) m = c +ᵥ pre x m := by
  ext y
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨x j, ⟨j, hj, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨j, hj, rfl⟩

theorem range_vadd {k : ℕ} (x : Fin (k + 1) → E4) (c : E4) :
    range (fun i => c + x i) = c +ᵥ range x := by
  ext y
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨x j, ⟨j, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨j, rfl⟩

theorem dir_vadd {k : ℕ} (x : Fin (k + 1) → E4) (c : E4) :
    (affineSpan ℝ (range fun i => c + x i)).direction = (affineSpan ℝ (range x)).direction := by
  rw [direction_affineSpan, direction_affineSpan, range_vadd, vectorSpan_vadd]

variable {X : Set E4} {k : ℕ} {x : Fin (k + 1) → E4}

theorem sI_vadd (hsites : LemSites) (hS : SmallSet X x) (c : E4) (i : ℕ) :
    sI (fun j => c + x j) i = sI x i := by
  unfold sI
  split_ifs with h
  · have hG := (chain_of_smallSet hS).good hsites hS.packing i
    rw [pre_vadd, (hG.circ.vadd c).cr2_eq (hG.ne.vadd_set)]
  · rfl

theorem qI_vadd (hsites : LemSites) (hS : SmallSet X x) (c a : E4) {i : ℕ} (hi : i ≤ k) :
    qI (fun j => c + x j) a i = c + qI x a i := by
  unfold qI
  rw [ite_eq_left hi, ite_eq_left hi]
  have hG := (chain_of_smallSet hS).good hsites hS.packing i
  rw [pre_vadd, (hG.circ.vadd c).cc_eq]

theorem apex_vadd (hsites : LemSites) (hS : SmallSet X x) (c e : E4) :
    apex (fun j => c + x j) e = c + apex x e := by
  unfold apex
  rw [qI_vadd hsites hS c 0 (le_refl k), sI_vadd hsites hS c k, add_assoc]

theorem isApexDir_vadd (c e : E4) : IsApexDir (fun j => c + x j) e ↔ IsApexDir x e := by
  unfold IsApexDir
  rw [dir_vadd]

theorem voronoi_vadd {c : E4} (hXc : ∀ w, c + w ∈ X ↔ w ∈ X) (y z : E4) :
    c + z ∈ voronoiCell X (c + y) ↔ z ∈ voronoiCell X y := by
  simp only [mem_voronoiCell, dist_add_left]
  constructor
  · intro h w hw
    have h1 := h (c + w) ((hXc w).2 hw)
    rwa [dist_add_left] at h1
  · intro h w hw
    have hw' : -c + w ∈ X := (hXc _).1 (by rwa [← add_assoc, add_neg_cancel, zero_add])
    have h1 := h _ hw'
    have e : w = c + (-c + w) := by abel
    rw [e, dist_add_left]
    exact h1

theorem apexDirs_vadd (hsites : LemSites) (hS : SmallSet X x) {c : E4}
    (hXc : ∀ w, c + w ∈ X ↔ w ∈ X) :
    apexDirs X (fun j => c + x j) = apexDirs X x := by
  ext e
  simp only [apexDirs, mem_ofPred_eq, isApexDir_vadd, apex_vadd hsites hS, voronoi_vadd hXc]

/-- The measure of a set of apex directions depends on the order only through the direction of
the affine span of its sites. -/
theorem apexMeas_eq_of_dir {y : Fin (k + 1) → E4}
    (h : (affineSpan ℝ (range x)).direction = (affineSpan ℝ (range y)).direction) (Γ : Set E4) :
    apexMeas x Γ = apexMeas y Γ :=
  congrArg (fun K : Submodule ℝ E4 => (4 - k : ℝ) * volume.real {w : Kᗮ |
    ∃ e ∈ Γ, ∃ t ∈ Ioo (0 : ℝ) 1, (w : E4) = t • e}) h

theorem apexMeas_vadd (c : E4) (Γ : Set E4) : apexMeas (fun j => c + x j) Γ = apexMeas x Γ :=
  apexMeas_eq_of_dir (dir_vadd x c) Γ

theorem apexMeas_perm (σ : Perm (Fin (k + 1))) (Γ : Set E4) : apexMeas (x ∘ σ) Γ = apexMeas x Γ :=
  apexMeas_eq_of_dir (by rw [σ.surjective.range_comp]) Γ

/-! ### The weight of an order -/

/-- The weight of an order: `1` for five sites, otherwise the measure of its apex directions. -/
def mW (X : Set E4) {k : ℕ} (x : Fin (k + 1) → E4) : ℝ :=
  if k = 4 then 1 else apexMeas x (apexDirs X x)

/-- `D h F` of Theorem 2.4 times the weight `mW` of the order. -/
def gW (X : Set E4) {k : ℕ} (x : Fin (k + 1) → E4) : ℝ :=
  Dfun k (sI x 1) (sI x 2) (sI x 3) (sI x 4) * √(sI x 1) * Fs (sI x 1) (sI x 2) (sI x 3) (sI x 4) *
    mW X x

theorem mW_nonneg (hS : SmallSet X x) : 0 ≤ mW X x := by
  unfold mW
  split_ifs with h
  · exact zero_le_one
  · have h5 := hS.card5
    simp only [Fintype.card_fin] at h5
    unfold apexMeas
    have : (0 : ℝ) ≤ 4 - k := by
      have : (k : ℝ) ≤ 4 := by exact_mod_cast (by omega : k ≤ 4)
      linarith
    exact mul_nonneg this measureReal_nonneg

theorem mW_vadd (hsites : LemSites) (hS : SmallSet X x) {c : E4} (hXc : ∀ w, c + w ∈ X ↔ w ∈ X) :
    mW X (fun j => c + x j) = mW X x := by
  unfold mW
  rw [apexDirs_vadd hsites hS hXc, apexMeas_vadd]

theorem gW_vadd (hsites : LemSites) (hS : SmallSet X x) {c : E4} (hXc : ∀ w, c + w ∈ X ↔ w ∈ X) :
    gW X (fun j => c + x j) = gW X x := by
  unfold gW
  rw [mW_vadd hsites hS hXc, sI_vadd hsites hS, sI_vadd hsites hS, sI_vadd hsites hS,
      sI_vadd hsites hS]

/-- The weight is the same for all orders of a set of sites (Proposition 2.9, clause 1 of
`StatedOnly.PropPartition`). -/
theorem mW_perm (hsites : LemSites) (D : PeriodicSet) (hS : SmallSet D.X x)
    (σ : Perm (Fin (k + 1))) :
    mW D.X (x ∘ σ) = mW D.X x := by
  have h1 := ((prop_partition hsites D (x 0) (hS.mem 0)).1 ⟨k, x, hS, rfl⟩).2.2 σ
  unfold mW
  rw [h1, apexMeas_perm]

/-! ### Small families under translations and reorderings -/

theorem SmallSet.vadd' (hS : SmallSet X x) {c : E4} (hXc : ∀ w, c + w ∈ X ↔ w ∈ X) :
    SmallSet X (fun j => c + x j) := by
  obtain ⟨o, r, hr, hd⟩ := hS.small
  exact { packing := hS.packing
          inj := fun a b h => hS.inj (add_left_cancel h)
          mem := fun j => (hXc _).2 (hS.mem j)
          card2 := hS.card2
          card5 := hS.card5
          small := ⟨c + o, r, hr, fun j => by rw [dist_add_left]; exact hd j⟩ }

theorem SmallSet.perm' (hS : SmallSet X x) (σ : Perm (Fin (k + 1))) : SmallSet X (x ∘ σ) := by
  obtain ⟨o, r, hr, hd⟩ := hS.small
  exact { packing := hS.packing
          inj := hS.inj.comp σ.injective
          mem := fun j => hS.mem (σ j)
          card2 := hS.card2
          card5 := hS.card5
          small := ⟨o, r, hr, fun j => hd (σ j)⟩ }

end

end D4Packing.Voronoi
