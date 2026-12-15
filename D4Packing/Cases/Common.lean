/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Counts.Defs

/-!
# Notation for Section 6 and Appendix E: `κ`, directions and cosines

The function `κ(y, z) = (y² + z² − 4)/(2yz)` of (4.1) and the bound (4.1) on the cosines of
separated points, the directions `x_i = y_i/s_i` and cosines `x_ij`, the monotonicity of `κ` on
`[2, 2.64]²`, the raising of numbers within intervals until they add up to `1` (the step of the
proofs of Lemmas 4.2, 6.3, 6.5 and E.2), and the class counts `n_r`.
-/

namespace D4Packing.Cases

open D4Packing.PackingBounds Real Finset
open scoped InnerProductSpace

/-- `κ(y, z) = (y² + z² − 4)/(2yz)`, as in (4.1). -/
noncomputable def kap (y z : ℝ) : ℝ := (y ^ 2 + z ^ 2 - 4) / (2 * y * z)

/-- The direction `y/|y|` of a point `y`. -/
noncomputable def dir (p : E4) : E4 := ‖p‖⁻¹ • p

/-- The cosine `x_ij = ⟨x_i, x_j⟩` of the directions of two points of a family. -/
noncomputable def xc {ι : Type*} (y : ι → E4) (i j : ι) : ℝ := ⟪dir (y i), dir (y j)⟫_ℝ

theorem kap_symm (y z : ℝ) : kap y z = kap z y := by
  unfold kap; rw [add_comm (y ^ 2)]; ring_nf

/-- (4.1): for `|p|, |q| ≥ 2` and `|p − q| ≥ 2`, `⟨p/|p|, q/|q|⟩ ≤ κ(|p|, |q|)`. -/
theorem inner_dir_le_kap {p q : E4} (hp : 2 ≤ ‖p‖) (hq : 2 ≤ ‖q‖) (hpq : 2 ≤ dist p q) :
    ⟪dir p, dir q⟫_ℝ ≤ kap ‖p‖ ‖q‖ := by
  have hp0 : 0 < ‖p‖ := by linarith
  have hq0 : 0 < ‖q‖ := by linarith
  have h1 : (4 : ℝ) ≤ ‖p - q‖ ^ 2 := by
    rw [← dist_eq_norm]; nlinarith
  rw [norm_sub_sq_real] at h1
  unfold dir kap
  rw [real_inner_smul_left, real_inner_smul_right]
  rw [le_div_iff₀ (by positivity)]
  have : ‖p‖⁻¹ * (‖q‖⁻¹ * ⟪p, q⟫_ℝ) * (2 * ‖p‖ * ‖q‖) = 2 * ⟪p, q⟫_ℝ := by
    field_simp
  rw [this]; linarith

theorem xc_le_kap {ι : Type*} {y : ι → E4} {i j : ι} (hi : 2 ≤ ‖y i‖) (hj : 2 ≤ ‖y j‖)
    (hij : 2 ≤ dist (y i) (y j)) : xc y i j ≤ kap ‖y i‖ ‖y j‖ :=
  inner_dir_le_kap hi hj hij

/-- The identity `κ(y, z) − κ(a, z) = ((y − a)/(2z))(1 + (4 − z²)/(ay))` of the proof of Lemma
4.2. -/
theorem kap_sub (a y z : ℝ) (ha : a ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    kap y z - kap a z = (y - a) / (2 * z) * (1 + (4 - z ^ 2) / (a * y)) := by
  unfold kap; field_simp; ring

theorem bracket_pos {a y z : ℝ} (ha : 2 ≤ a) (hy : 2 ≤ y) (hz : z ≤ 2.64) (hz2 : 0 ≤ z) :
    0 < 1 + (4 - z ^ 2) / (a * y) := by
  have hay : 4 ≤ a * y := by nlinarith
  have hpos : 0 < a * y := by linarith
  have : -(a * y) < 4 - z ^ 2 := by nlinarith
  have h2 : -1 < (4 - z ^ 2) / (a * y) := by
    rw [lt_div_iff₀ hpos]; linarith
  linarith

theorem kap_mono_left {a y z : ℝ} (ha : 2 ≤ a) (hay : a ≤ y) (hz : 2 ≤ z) (hz' : z ≤ 2.64) :
    kap a z ≤ kap y z := by
  have h := kap_sub a y z (by linarith) (by linarith) (by linarith)
  have hb := bracket_pos ha (le_trans ha hay) hz' (by linarith)
  have : 0 ≤ (y - a) / (2 * z) * (1 + (4 - z ^ 2) / (a * y)) :=
    mul_nonneg (div_nonneg (by linarith) (by linarith)) hb.le
  linarith

theorem kap_mono_right {y z w : ℝ} (hy : 2 ≤ y) (hy' : y ≤ 2.64) (hz : 2 ≤ z) (hzw : z ≤ w) :
    kap y z ≤ kap y w := by
  rw [kap_symm y z, kap_symm y w]; exact kap_mono_left hz hzw hy hy'

theorem kap_mono {y z y' z' : ℝ} (hy : 2 ≤ y) (hyy : y ≤ y') (hy' : y' ≤ 2.64) (hz : 2 ≤ z)
    (hzz : z ≤ z')
    (hz' : z' ≤ 2.64) : kap y z ≤ kap y' z' :=
  le_trans (kap_mono_left hy hyy hz (le_trans hzz hz'))
    (kap_mono_right (le_trans hy hyy) hy' hz hzz)

theorem kap_264 : kap 2.64 2.64 = 1 - 2 / 2.64 ^ 2 := by unfold kap; norm_num

theorem kap_le_top {y z : ℝ} (hy : 2 ≤ y) (hy' : y ≤ 2.64) (hz : 2 ≤ z) (hz' : z ≤ 2.64) :
    kap y z ≤ 1 - 2 / 2.64 ^ 2 := by
  rw [← kap_264]; exact kap_mono hy hy' le_rfl hz hz' le_rfl

/-- The raising step: numbers `lo_i ≤ hi_i` with `Σ lo_i ≤ 1 ≤ Σ hi_i` can be raised within
`[lo_i, hi_i]` until they add up to `1`. -/
theorem raise {ι : Type*} [Fintype ι] (lo hi : ι → ℝ) (hle : ∀ i, lo i ≤ hi i) (hlo : ∑ i, lo i ≤ 1)
    (hhi : 1 ≤ ∑ i, hi i) : ∃ u : ι → ℝ, (∀ i, lo i ≤ u i ∧ u i ≤ hi i) ∧ ∑ i, u i = 1 := by
  set D := ∑ i, hi i - ∑ i, lo i with hD
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ D by rw [hD]; linarith) with h0 | hpos
  · refine ⟨lo, fun i => ⟨le_rfl, hle i⟩, ?_⟩
    linarith
  · set lam := (1 - ∑ i, lo i) / D with hlam
    have hl0 : 0 ≤ lam := div_nonneg (by linarith) hpos.le
    have hl1 : lam ≤ 1 := by rw [hlam, div_le_one hpos]; linarith
    refine ⟨fun i => lo i + lam * (hi i - lo i), fun i => ⟨?_, ?_⟩, ?_⟩
    · have := hle i; nlinarith
    · have := hle i; nlinarith
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← hD, hlam]
      field_simp; ring

/-- The number `n_r` of points of class `r`. -/
def ncl {ι κ : Type*} [Fintype ι] [DecidableEq κ] (cl : ι → κ) (r : κ) : ℕ :=
  (univ.filter (fun i => cl i = r)).card

theorem sum_ncl {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (cl : ι → κ) (h : κ → ℝ) :
    ∑ r, (ncl cl r : ℝ) * h r = ∑ i, h (cl i) := by
  rw [← Finset.sum_fiberwise univ cl (fun i => h (cl i))]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.1 hi).2])]
  rw [Finset.sum_const, nsmul_eq_mul]; rfl

theorem le_one_of_sum {ι : Type*} [Fintype ι] (t : ι → ℝ) (h0 : ∀ i, 0 ≤ t i) (hs : ∑ i, t i ≤ 1)
    (k : ι) : t k ≤ 1 :=
  le_trans (Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ k)) hs

end D4Packing.Cases
