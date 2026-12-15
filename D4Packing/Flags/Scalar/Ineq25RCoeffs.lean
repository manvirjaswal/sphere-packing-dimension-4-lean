/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq25RZ

/-!
# The coefficients of `𝓡_*` in the certificate package

On `0 ≤ B < 1`, the certificate package's coefficient `Rj(j)` of `S_j(r)(2ξ/(2+B))ʲ` in `𝓡_*`, a
polynomial in `B` with rounded coefficients, is at most `10²²` times the exact one.
-/

namespace D4Packing.Scalar

open D4Packing.CellBounds Real Finset Dep D4Packing.PackingBounds

/-- The coefficient of `S_j(r)(2ξ/(2+B))ʲ/(j+1)` in `𝓡_*` apart from `ε₂`:
`Z_j (B²P_w(1−B) − Bʲ)/(1−B) + Bʲ Σ_{i≤42−j} α_ij (1 + B + ⋯ + B^(i−1))`. -/
noncomputable def Rc (j : ℕ) (B : ℝ) : ℝ :=
  (Acst - 8) / (8 * π) * cR j * ((B ^ 2 * bern coW (1 - B) - B ^ j) / (1 - B))
    + 6 * Acst / π ^ 2 * ∑ i ∈ range (43 - j), (alphaQ i j : ℝ) * ((1 - B ^ i) * B ^ j / (1 - B))

theorem geom_div {B : ℝ} (hB1 : B < 1) (i : ℕ) : ∑ k ∈ range i, B ^ k = (1 - B ^ i) / (1 - B) := by
  have hB : B - 1 ≠ 0 := by intro h; linarith
  rw [geom_sum_eq (by intro h; linarith) i]
  field_simp
  ring

theorem angular_pi1_le (i j : ℕ) (hij : i + j < 43) :
    ((Dep.angular i j Dep.pi1 : ℚ) : ℝ) ≤ 6 * Acst / π ^ 2 * (alphaQ i j : ℝ) := by
  rw [angular_real i j hij _ pi1_ne]
  apply mul_le_mul_of_nonneg_right _ (alphaQ_nonneg i j hij)
  apply div_le_div_of_nonneg_left (by linarith [Acst_gt8]) (by positivity)
  exact pow_le_pow_left₀ pi_pos.le (by linarith [lt_pi1]) 2

/-- The certificate package's `Rj(j)` is at most `10²² (Rc j B − [j = 0] ε₂)/(j+1)`, the exact
coefficient of `S_j(r)(2ξ/(2+B))ʲ` in `𝓡_*` scaled by `10²²`. -/
theorem evRj_le (j : ℕ) (hj : j ≤ 42) {B : ℝ} (hB0 : 0 ≤ B) (hB1 : B < 1) :
    evZ (Dep.Rj 42 j) B ≤ (Dep.Sc : ℝ) * (Rc j B - if j = 0 then (eps2Q : ℝ) else 0) / (j + 1) := by
  have hB : 0 < 1 - B := by linarith
  have hS : (0 : ℝ) ≤ (Dep.Sc : ℝ) := by rw [Sc_real]; positivity
  unfold Dep.Rj
  simp only
  have hj1 : (0 : ℤ) < (j : ℤ) + 1 := by omega
  have hmap := evZ_map_le (fun c => Int.fdiv c ((j : ℤ) + 1)) (1 / ((j : ℝ) + 1))
    (fun c =>
        by have := fdiv_le c _ hj1; push_cast at this ⊢; rw [div_eq_mul_one_div] at this; linarith)
    hB0 (((List.range (42 - j)).map fun i' => psmul (Dep.lowerZ (Dep.angular (i' + 1) j Dep.pi1))
      (pmul (pmon j) (List.replicate (i' + 1) 1))).foldl padd (Dep.radial 42 j))
  refine hmap.trans ?_
  rw [evZ_foldl_padd, List.map_map, lsum_range]
  have hrad := ev_radial_le j hj hB0 hB1
  have hterm : ∀ i' ∈ range (42 - j),
      ((fun p => evZ p B) ∘ fun i' => psmul (Dep.lowerZ (Dep.angular (i' + 1) j Dep.pi1))
        (pmul (pmon j) (List.replicate (i' + 1) 1))) i' ≤
      (Dep.Sc : ℝ) * (6 * Acst / π ^ 2 *
          ((alphaQ (i' + 1) j : ℝ) * ((1 - B ^ (i' + 1)) * B ^ j / (1 - B)))) := by
    intro i' hi'
    simp only [mem_range] at hi'
    simp only [Function.comp, evZ_psmul, evZ_pmul, evZ_pmon, evZ_replicate_one, geom_div hB1]
    have hw : 0 ≤ B ^ j * ((1 - B ^ (i' + 1)) / (1 - B)) := by
      apply mul_nonneg (pow_nonneg hB0 _) (div_nonneg _ hB.le)
      linarith [pow_le_one₀ hB0 hB1.le (n := i' + 1)]
    have h1 := lowerZ_le (Dep.angular (i' + 1) j Dep.pi1)
    have h2 := angular_pi1_le (i' + 1) j (by omega)
    have h3 : (Dep.lowerZ (Dep.angular (i' + 1) j Dep.pi1) : ℝ) ≤
        (Dep.Sc : ℝ) * (6 * Acst / π ^ 2 * (alphaQ (i' + 1) j : ℝ)) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 hS)
    calc (Dep.lowerZ (Dep.angular (i' + 1) j Dep.pi1) : ℝ) * (B ^ j *
        ((1 - B ^ (i' + 1)) / (1 - B)))
        ≤ (Dep.Sc : ℝ) * (6 * Acst / π ^ 2 * (alphaQ (i' + 1) j : ℝ)) * (B ^ j *
            ((1 - B ^ (i' + 1)) / (1 - B))) :=
          mul_le_mul_of_nonneg_right h3 hw
      _ = _ := by ring
  have hsum := sum_le_sum hterm
  have hsplit : ∑ i ∈ range (43 - j), (alphaQ i j : ℝ) * ((1 - B ^ i) * B ^ j / (1 - B)) =
      ∑ i' ∈ range (42 - j), (alphaQ (i' + 1) j : ℝ) * ((1 - B ^ (i' + 1)) * B ^ j / (1 - B)) := by
    rw [show 43 - j = (42 - j) + 1 by omega, sum_range_succ']
    simp
  have hj0 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  rw [← mul_sum, ← mul_sum] at hsum
  unfold Rc
  rw [hsplit, mul_comm (1 / ((j : ℝ) + 1)), ← div_eq_mul_one_div, div_le_div_iff_of_pos_right hj0]
  linarith

end D4Packing.Scalar
