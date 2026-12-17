/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Bridge.ItemA
import D4Packing.Bridge.Chebyshev17
import D4Packing.Bridge.Cases
import D4Packing.Bridge.RowM12HighData

/-!
# The row `m = 12`, `Σ ≥ 3/10` of the table of Appendix D

Item (a) of Section D.5 with `e = 0` on `[3/10, 39/25]` and `κ̄ = c_*`: with the numbers of the
data file `RowM12HighData`, every `(4,24,318/625)` code with `m = 12` and `Σ ≥ 3/10` has
`𝓕 ≥ 1.3868673`. The minima of `r_𝖠` and `r_𝖡` are bounded in Lean by Bernstein coefficients on
subintervals, and nothing is assumed.
-/

namespace D4Packing.Bridge
open Finset

theorem topZ_nonneg (k : ℕ) : 0 ≤ topZ k := by
  unfold topZ
  split <;> norm_num

theorem topZsum_eq (t : ℝ) :
    ∑ k ∈ Finset.Icc 1 17, topZ k * Zk k t
      = topZ 1 * (D4Packing.TwoClass.Uk 1 t / 2) + topZ 2 * (D4Packing.TwoClass.Uk 2 t / 3)
        + topZ 3 * (D4Packing.TwoClass.Uk 3 t / 4) + topZ 4 * (D4Packing.TwoClass.Uk 4 t / 5)
        + topZ 5 * (D4Packing.TwoClass.Uk 5 t / 6) + topZ 10 * (D4Packing.TwoClass.Uk 10 t / 11)
        + topZ 11 * (D4Packing.TwoClass.Uk 11 t / 12)
        + topZ 17 * (D4Packing.TwoClass.Uk 17 t / 18) := by
  rw [sum_Icc17]
  unfold Zk
  simp only [topZ]
  push_cast
  ring

theorem topPA_eq (t : ℝ) :
    topPA t =
        hfun t - ∑ k ∈ Finset.Icc 1 17, topZ k * Zk k t + (topWhi - topWlo) * (1 + t) - topMuA := by
  rw [topZsum_eq]
  unfold topPA topWhi topWlo topMuA hfun
  simp only [topZ, Uk_e17, Uk_e16, Uk_e15, Uk_e14, Uk_e13, Uk_e12, Uk_e11, Uk_e10, Uk_e9,
    Uk_e8, Uk_e7, Uk_e6, Uk_e5, Uk_e4, Uk_e3, Uk_e2, Uk_e1, Uk_e0]
  ring

theorem topPB1_eq (t : ℝ) :
    topPB1 t =
        hfun t - ∑ k ∈ Finset.Icc 1 17, topZ k * Zk k t - topWE / 4 * (t + 1 / 2) ^ 2 - topMuB := by
  rw [topZsum_eq]
  unfold topPB1 topWE topMuB hfun
  simp only [topZ, Uk_e17, Uk_e16, Uk_e15, Uk_e14, Uk_e13, Uk_e12, Uk_e11, Uk_e10, Uk_e9,
    Uk_e8, Uk_e7, Uk_e6, Uk_e5, Uk_e4, Uk_e3, Uk_e2, Uk_e1, Uk_e0]
  ring

theorem topPB2_eq (t : ℝ) :
    topPB2 t = hfun t - ∑ k ∈ Finset.Icc 1 17, topZ k * Zk k t - topWE / 4 * t ^ 2 - topMuB := by
  rw [topZsum_eq]
  unfold topPB2 topWE topMuB hfun
  simp only [topZ, Uk_e17, Uk_e16, Uk_e15, Uk_e14, Uk_e13, Uk_e12, Uk_e11, Uk_e10, Uk_e9,
    Uk_e8, Uk_e7, Uk_e6, Uk_e5, Uk_e4, Uk_e3, Uk_e2, Uk_e1, Uk_e0]
  ring

theorem topPB3_eq (t : ℝ) :
    topPB3 t =
        hfun t - ∑ k ∈ Finset.Icc 1 17, topZ k * Zk k t - topWE / 4 * (t - 1 / 2) ^ 2 - topMuB := by
  rw [topZsum_eq]
  unfold topPB3 topWE topMuB hfun
  simp only [topZ, Uk_e17, Uk_e16, Uk_e15, Uk_e14, Uk_e13, Uk_e12, Uk_e11, Uk_e10, Uk_e9,
    Uk_e8, Uk_e7, Uk_e6, Uk_e5, Uk_e4, Uk_e3, Uk_e2, Uk_e1, Uk_e0]
  ring

theorem top_bound : -12 * (topZ 1 + topZ 2 + topZ 3 + topZ 4 + topZ 5 + topZ 6 + topZ 7 + topZ 8
    + topZ 9 + topZ 10 + topZ 11 + topZ 12 + topZ 13 + topZ 14 + topZ 15 + topZ 16 + topZ 17)
    + topWE * 0 + topWlo * (3 / 10) - topWhi * (39 / 25) + 12 * topMuA + 264 * topMuB
    = 86679216639 / 62500000000 := by
  unfold topWE topWlo topWhi topMuA topMuB
  simp only [topZ]
  norm_num

/-- **The row `m = 12`, `Σ ≥ 3/10` of the table of Appendix D.** With `e = 0` on `[3/10, 39/25]`,
item (a) gives `𝓕 ≥ 1.3868673` (the paper prints `1.38`) for `Σ ≥ 3/10`. (For every
`(4,24,318/625)` code with `m = 12`; the certificate is proved in Lean.) -/
theorem caseTop : CaseTop := by
  intro W hW hm hS
  have hwE : (0 : ℝ) ≤ topWE := by unfold topWE; norm_num
  have hS1 : SigmaW W ≤ 39 / 25 := by
    have := SigmaW_le hW
    rw [hm] at this
    norm_num at this ⊢
    linarith
  have h := itemA_bound hW hm 17 topZ (fun k _ _ => topZ_nonneg k) topWE topWlo topWhi 0 (3 / 10)
    (39 / 25) topMuA topMuB (87 / 100) hwE (by unfold topWlo; norm_num) (by unfold topWhi; norm_num)
    (Emean_nonneg hW) hS hS1 (fun i j _ hs => not_lt.mp hs) ?_ ?_
  · rw [sum_Icc17, top_bound] at h
    norm_num at h ⊢
    linarith
  · intro p h1 h2
    have h3 := topPA_nonneg p (by linarith) (by linarith)
    rw [topPA_eq] at h3
    linarith
  · intro x h1 h2
    have hd1 : topWE / 4 * dist3sq x ≤ topWE / 4 * (x + 1 / 2) ^ 2 :=
      mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
    have hd2 : topWE / 4 * dist3sq x ≤ topWE / 4 * x ^ 2 :=
      mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
    have hd3 : topWE / 4 * dist3sq x ≤ topWE / 4 * (x - 1 / 2) ^ 2 :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
    by_cases c1 : x ≤ -(1 / 4 : ℝ)
    · have h3 := topPB1_nonneg x (by linarith) (by linarith)
      rw [topPB1_eq] at h3
      linarith
    · by_cases c2 : x ≤ (1 / 4 : ℝ)
      · have h3 := topPB2_nonneg x (by linarith) (by linarith)
        rw [topPB2_eq] at h3
        linarith
      · have h3 := topPB3_nonneg x (by linarith) (by linarith)
        rw [topPB3_eq] at h3
        linarith

end D4Packing.Bridge
