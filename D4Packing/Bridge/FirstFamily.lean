/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Bridge.Triangle

/-!
# The first family of (D.2) and its residuals

The quantities `‖F_𝖬 + v F_𝖴‖² ≥ 0` of (D.2), written as sums over the pairs, and the step of
Section D.2 before (D.3): with multipliers `w_s ≥ 0` at degrees `k_s ≥ 1`,
`𝓕 ≥ C₀ + Σ_𝖷 Σ_{pairs in 𝖷} r_𝖷` with `C₀ = −Σ_s w_s (2m + n v_s²)`. Here `F_𝖬` and `F_𝖴` are
the sums of the unit vectors `f_i` with `⟨f_i, f_j⟩ = Z_k(x_ij)` over the matched and over the
unmatched points, and `n = 24 − 2m`.
-/

namespace D4Packing.Bridge
open Finset
noncomputable section
open Classical

/-- Lemma 4.1 (a) with weights `c_i`, read as `‖Σ_i c_i f_i‖² ≥ 0` for the vectors `f_i` of
Section D.1. -/
theorem quad_test (k : ℕ) (hk : 1 ≤ k) (W : Fin 24 → E4) (hW : ∀ i, ‖W i‖ = 1) (cf : Fin 24 → ℝ) :
    0 ≤ ∑ i, cf i ^ 2 + 2 * psum (fun i j => cf i * cf j * Zk k (inner ℝ (W i) (W j))) := by
  have h := D4Packing.KernelPSD.zonalPSD k hk 24 W cf hW
  have e : ∑ i, ∑ j, cf i * cf j * Zk k (inner ℝ (W i) (W j))
      = (∑ i, ∑ j,
          cf i * cf j * D4Packing.TwoClass.Uk k (inner ℝ (W i) (W j))) / ((k : ℝ) + 1) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold Zk; ring
  have h0 : 0 ≤ ∑ i, ∑ j, cf i * cf j * Zk k (inner ℝ (W i) (W j)) := by
    rw [e]; exact div_nonneg h (by positivity)
  have hs := sum_sum_eq_two_psum (fun i j => cf i * cf j * Zk k (inner ℝ (W i) (W j)))
    (fun i j => by rw [real_inner_comm]; ring)
  have hd : ∑ i : Fin 24, cf i * cf i * Zk k (inner ℝ (W i) (W i)) = ∑ i, cf i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_self_of_unit (hW i), Zk_one]; ring
  rw [hs, hd] at h0
  linarith

/-- The residual `𝓗 − 2 Σ_s w_s c_s Z_{k_s}` that the terms `w_s ‖F_𝖬 + v_s F_𝖴‖²` of degrees
`k_s` leave on a set of pairs: `c_s = 1` on 𝖠 and 𝖡, `c_s = v_s` on 𝖢, `c_s = v_s²` on 𝖣. -/
def mixR (T : ℕ) (kk : Fin T → ℕ) (ww cc : Fin T → ℝ) (t : ℝ) : ℝ :=
  hfun t - 2 * ∑ s, ww s * cc s * Zk (kk s) t

/-- The step of Section D.2 before (D.3), for the first family of (D.2): subtracting
`w_s ‖F_𝖬 + v_s F_𝖴‖²` (`w_s ≥ 0`, `k_s ≥ 1`) leaves `𝓕 ≥ C₀ + Σ_𝖷 Σ_{pairs in 𝖷} r_𝖷` with
`C₀ = −Σ_s w_s (2m + n v_s²)`. -/
theorem mix_bound {W : Fin 24 → E4} (hW : IsCode (318 / 625) W) (T : ℕ) (kk : Fin T → ℕ)
    (vv ww : Fin T → ℝ) (hk : ∀ s, 1 ≤ kk s) (hw : ∀ s, 0 ≤ ww s) :
    -(∑ s, ww s * (2 * (mStrong W : ℝ) + (24 - 2 * (mStrong W : ℝ)) * vv s ^ 2))
      + psum (typed W (mixR T kk ww fun _ => 1) (mixR T kk ww fun _ => 1) (mixR T kk ww vv)
          (mixR T kk ww fun s => vv s ^ 2)) ≤ Fen W := by
  set cf : Fin T → Fin 24 → ℝ := fun s i => iM W i + vv s * iU W i with hcf
  have hpt : ∀ i j, typed W (mixR T kk ww fun _ => 1) (mixR T kk ww fun _ => 1) (mixR T kk ww vv)
      (mixR T kk ww fun s => vv s ^ 2) i j
      = hfun (inner ℝ (W i) (W j))
        - 2 * ∑ s, ww s * (cf s i * cf s j * Zk (kk s) (inner ℝ (W i) (W j))) := by
    intro i j
    by_cases hi : Matched W i
    · by_cases hj : Matched W j
      · have ht : typed W (mixR T kk ww fun _ => 1) (mixR T kk ww fun _ => 1) (mixR T kk ww vv)
            (mixR T kk ww fun s => vv s ^ 2) i j =
                mixR T kk ww (fun _ => 1) (inner ℝ (W i) (W j)) := by
          unfold typed
          by_cases hs : Strong W i j
          · rw [ite_eq_left hs]
          · rw [ite_eq_right hs, ite_eq_left ⟨hi, hj⟩]
        rw [ht]
        unfold mixR
        congr 2
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [hcf, iM_pos hi, iM_pos hj, iU_neg hi, iU_neg hj]
        ring
      · have hs : ¬ Strong W i j := fun h => hj ⟨i, h.symm⟩
        have ht : typed W (mixR T kk ww fun _ => 1) (mixR T kk ww fun _ => 1) (mixR T kk ww vv)
            (mixR T kk ww fun s => vv s ^ 2) i j = mixR T kk ww vv (inner ℝ (W i) (W j)) := by
          unfold typed
          rw [ite_eq_right hs, ite_eq_right (fun h => hj h.2), ite_eq_left (Or.inl hi)]
        rw [ht]
        unfold mixR
        congr 2
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [hcf, iM_pos hi, iM_neg hj, iU_neg hi, iU_pos hj]
        ring
    · have hs : ¬ Strong W i j := fun h => hi ⟨j, h⟩
      by_cases hj : Matched W j
      · have ht : typed W (mixR T kk ww fun _ => 1) (mixR T kk ww fun _ => 1) (mixR T kk ww vv)
            (mixR T kk ww fun s => vv s ^ 2) i j = mixR T kk ww vv (inner ℝ (W i) (W j)) := by
          unfold typed
          rw [ite_eq_right hs, ite_eq_right (fun h => hi h.1), ite_eq_left (Or.inr hj)]
        rw [ht]
        unfold mixR
        congr 2
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [hcf, iM_neg hi, iM_pos hj, iU_pos hi, iU_neg hj]
        ring
      · have ht : typed W (mixR T kk ww fun _ => 1) (mixR T kk ww fun _ => 1) (mixR T kk ww vv)
            (mixR T kk ww fun s => vv s ^ 2) i j
            = mixR T kk ww (fun s => vv s ^ 2) (inner ℝ (W i) (W j)) := by
          unfold typed
          rw [ite_eq_right hs, ite_eq_right (fun h => hi h.1), ite_eq_right (fun h => h.elim hi hj)]
        rw [ht]
        unfold mixR
        congr 2
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [hcf, iM_neg hi, iM_neg hj, iU_pos hi, iU_pos hj]
        ring
  have hps : psum (typed W (mixR T kk ww fun _ => 1) (mixR T kk ww fun _ => 1) (mixR T kk ww vv)
      (mixR T kk ww fun s => vv s ^ 2))
      = Fen W - 2 * ∑ s,
          ww s * psum (fun i j => cf s i * cf s j * Zk (kk s) (inner ℝ (W i) (W j))) := by
    have : typed W (mixR T kk ww fun _ => 1) (mixR T kk ww fun _ => 1) (mixR T kk ww vv)
        (mixR T kk ww fun s => vv s ^ 2)
        = fun i j => hfun (inner ℝ (W i) (W j))
          - 2 * ∑ s, ww s * (cf s i * cf s j * Zk (kk s) (inner ℝ (W i) (W j))) := by
      funext i j; exact hpt i j
    rw [this, psum_sub (fun i j => hfun (inner ℝ (W i) (W j))), psum_const_mul 2, psum_finset_sum]
    congr 2
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [psum_const_mul]
  have hsq : ∀ s, ∑ i, cf s i ^ 2
      = 2 * (mStrong W : ℝ) + (24 - 2 * (mStrong W : ℝ)) * vv s ^ 2 := by
    intro s
    have : ∀ i, cf s i ^ 2 = iM W i + vv s ^ 2 * iU W i := by
      intro i
      by_cases hi : Matched W i
      · simp only [hcf, iM_pos hi, iU_neg hi]; ring
      · simp only [hcf, iM_neg hi, iU_pos hi]; ring
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, ← Finset.mul_sum, sum_iM hW,
      sum_iU hW]
    ring
  have hq : ∀ s, -(ww s * (2 * (mStrong W : ℝ) + (24 - 2 * (mStrong W : ℝ)) * vv s ^ 2))
      ≤ 2 * (ww s * psum (fun i j => cf s i * cf s j * Zk (kk s) (inner ℝ (W i) (W j)))) := by
    intro s
    have h := quad_test (kk s) (hk s) W hW.unit (cf s)
    rw [hsq s] at h
    have := mul_nonneg (hw s) h
    linarith
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hq s
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at hsum
  rw [hps]
  linarith

end

end D4Packing.Bridge
