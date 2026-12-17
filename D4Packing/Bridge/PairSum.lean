/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Bridge.LemmaD1
import D4Packing.Bridge.Count

/-!
# Sums over the pairs

Sums `Σ_{i<j} g(x_ij)` over the 276 pairs of a code: linearity, monotonicity in `g` on `[−1, a]`,
the bound (D.1) summed with nonnegative multipliers, the sum `m` of the indicator of `t < −c_*`, the
total defect `Σ` with `0 ≤ Σ ≤ 0.13 m`, and the mean line energy `E` of Section D.3.
-/

namespace D4Packing.Bridge
open Finset
noncomputable section

theorem pairSum_add (f g : ℝ → ℝ) (W : Fin 24 → E4) :
    pairSum (fun t => f t + g t) W = pairSum f W + pairSum g W :=
  psum_add (fun i j => f (inner ℝ (W i) (W j))) (fun i j => g (inner ℝ (W i) (W j)))

theorem pairSum_sub (f g : ℝ → ℝ) (W : Fin 24 → E4) :
    pairSum (fun t => f t - g t) W = pairSum f W - pairSum g W :=
  psum_sub (fun i j => f (inner ℝ (W i) (W j))) (fun i j => g (inner ℝ (W i) (W j)))

theorem pairSum_const_mul (c : ℝ) (f : ℝ → ℝ) (W : Fin 24 → E4) :
    pairSum (fun t => c * f t) W = c * pairSum f W :=
  psum_const_mul c (fun i j => f (inner ℝ (W i) (W j)))

theorem pairSum_const (c : ℝ) (W : Fin 24 → E4) : pairSum (fun _ => c) W = 276 * c := psum_const c

theorem pairSum_mono {a : ℝ} {W : Fin 24 → E4} (hW : IsCode a W) {f g : ℝ → ℝ}
    (h : ∀ t : ℝ, -1 ≤ t → t ≤ a → f t ≤ g t) : pairSum f W ≤ pairSum g W :=
  psum_mono fun i j hij => h _ (neg_one_le_inner (hW.unit i) (hW.unit j)) (hW.cap i j hij.ne)

theorem pairSum_zsum (K : ℕ) (z : ℕ → ℝ) (W : Fin 24 → E4) :
    pairSum (fun t => ∑ k ∈ Finset.Icc 1 K, z k * Zk k t) W
      = ∑ k ∈ Finset.Icc 1 K, z k * pairSum (Zk k) W := by
  unfold pairSum
  rw [psum_finset_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [psum_const_mul]

/-- (D.1) summed with nonnegative multipliers `z_k`. -/
theorem zsum_ge (K : ℕ) (z : ℕ → ℝ) (hz : ∀ k, 1 ≤ k → k ≤ K → 0 ≤ z k) (W : Fin 24 → E4)
    (hW : ∀ i, ‖W i‖ = 1) :
    -12 * ∑ k ∈ Finset.Icc 1 K, z k ≤ ∑ k ∈ Finset.Icc 1 K, z k * pairSum (Zk k) W := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  have := mul_le_mul_of_nonneg_left (eq_zonal12 k hk.1 W hW) (hz k hk.1 hk.2)
  linarith

/-- With `ũ` the indicator of `t < −c_*`, `Σ_{i<j} ũ(x_ij) = m` (Section D.1). -/
theorem pairSum_ind (W : Fin 24 → E4) :
    pairSum (fun t => if t < -(87 / 100 : ℝ) then 1 else 0) W = (mStrong W : ℝ) := by
  unfold pairSum psum mStrong
  rw [Finset.card_filter]
  push_cast
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : i < j <;> by_cases h2 : inner ℝ (W i) (W j) < -(87 / 100 : ℝ) <;> simp [h1, h2]

theorem SigmaW_eq (W : Fin 24 → E4) :
    SigmaW W = pairSum (fun t => if t < -(87 / 100 : ℝ) then 1 + t else 0) W := rfl

/-- `Σ ≤ 0.13 m`, as each defect `1 + x_ii'` is below `0.13` (Section D.3). -/
theorem SigmaW_le {a : ℝ} {W : Fin 24 → E4} (hW : IsCode a W) :
    SigmaW W ≤ 13 / 100 * (mStrong W : ℝ) := by
  rw [SigmaW_eq, ← pairSum_ind, ← pairSum_const_mul]
  refine pairSum_mono hW fun t _ _ => ?_
  split_ifs with h
  · linarith
  · norm_num

theorem SigmaW_nonneg {a : ℝ} {W : Fin 24 → E4} (hW : IsCode a W) : 0 ≤ SigmaW W := by
  have h : pairSum (fun _ => (0 : ℝ)) W ≤ SigmaW W := by
    rw [SigmaW_eq]
    refine pairSum_mono hW fun t h1 _ => ?_
    split_ifs <;> linarith
  rw [pairSum_const] at h
  linarith

/-- `dist(x, {−½, 0, ½})²`. -/
def dist3sq (x : ℝ) : ℝ := min (min ((x + 1 / 2) ^ 2) (x ^ 2)) ((x - 1 / 2) ^ 2)

theorem dist3sq_nonneg (x : ℝ) : 0 ≤ dist3sq x :=
  le_min (le_min (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

/-- The mean line energy `E = ¼ Σ dist(x_ij, {−½, 0, ½})²` of Section D.3, the sum over the pairs
that are not strong; for `m = 12` these are the 264 cross pairs. -/
def Emean (W : Fin 24 → E4) : ℝ :=
  1 / 4 * pairSum (fun t => if t < -(87 / 100 : ℝ) then 0 else dist3sq t) W

theorem Emean_nonneg {a : ℝ} {W : Fin 24 → E4} (hW : IsCode a W) : 0 ≤ Emean W := by
  have h : pairSum (fun _ => (0 : ℝ)) W
      ≤ pairSum (fun t => if t < -(87 / 100 : ℝ) then 0 else dist3sq t) W := by
    refine pairSum_mono hW fun t _ _ => ?_
    split_ifs
    · exact le_rfl
    · exact dist3sq_nonneg t
  rw [pairSum_const] at h
  unfold Emean
  linarith

end

end D4Packing.Bridge
