/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Bridge.LemmaD1
import D4Packing.Bridge.Cases
import D4Packing.Bridge.RowM8Data

/-!
# The row `m ≤ 8` of the table of Appendix D

Lemma D.1 with `ũ` the indicator of `t < −c_*`, so that `Σ_{i<j} ũ(x_ij) = m`, and `b̃ = 8`: with
the numbers of the data file `RowM8Data`, every `(4,24,318/625)` code with `m ≤ 8` has
`𝓕 ≥ 2.4181989` (Section D.1). The inequality of Lemma D.1 is proved in Lean on `[−1, −c_*]`, with
the term `λ`, and on `[−c_*, a]`, without it; nothing is assumed.
-/

namespace D4Packing.Bridge
open Finset

theorem sum_Icc_1_17 (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 17, f k = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11
      + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 := by
  have hI : Finset.Icc 1 17
      = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17} : Finset ℕ) := by decide
  rw [hI]
  simp [Finset.sum_insert]
  ring

theorem m8P2_eq (t : ℝ) : m8P2 t = hfun t - m8Base - ∑ k ∈ Finset.Icc 1 17, m8C k * Zk k t := by
  have u0 : D4Packing.TwoClass.Uk 0 t = 1 := rfl
  have u1 : D4Packing.TwoClass.Uk 1 t = 2 * t := rfl
  have u2 : D4Packing.TwoClass.Uk 2 t =
      2 * t * D4Packing.TwoClass.Uk 1 t - D4Packing.TwoClass.Uk 0 t := rfl
  have u3 : D4Packing.TwoClass.Uk 3 t =
      2 * t * D4Packing.TwoClass.Uk 2 t - D4Packing.TwoClass.Uk 1 t := rfl
  have u4 : D4Packing.TwoClass.Uk 4 t =
      2 * t * D4Packing.TwoClass.Uk 3 t - D4Packing.TwoClass.Uk 2 t := rfl
  have u5 : D4Packing.TwoClass.Uk 5 t =
      2 * t * D4Packing.TwoClass.Uk 4 t - D4Packing.TwoClass.Uk 3 t := rfl
  have u6 : D4Packing.TwoClass.Uk 6 t =
      2 * t * D4Packing.TwoClass.Uk 5 t - D4Packing.TwoClass.Uk 4 t := rfl
  have u7 : D4Packing.TwoClass.Uk 7 t =
      2 * t * D4Packing.TwoClass.Uk 6 t - D4Packing.TwoClass.Uk 5 t := rfl
  have u8 : D4Packing.TwoClass.Uk 8 t =
      2 * t * D4Packing.TwoClass.Uk 7 t - D4Packing.TwoClass.Uk 6 t := rfl
  have u9 : D4Packing.TwoClass.Uk 9 t =
      2 * t * D4Packing.TwoClass.Uk 8 t - D4Packing.TwoClass.Uk 7 t := rfl
  have u10 : D4Packing.TwoClass.Uk 10 t =
      2 * t * D4Packing.TwoClass.Uk 9 t - D4Packing.TwoClass.Uk 8 t := rfl
  have u11 : D4Packing.TwoClass.Uk 11 t =
      2 * t * D4Packing.TwoClass.Uk 10 t - D4Packing.TwoClass.Uk 9 t := rfl
  have u12 : D4Packing.TwoClass.Uk 12 t =
      2 * t * D4Packing.TwoClass.Uk 11 t - D4Packing.TwoClass.Uk 10 t := rfl
  have u13 : D4Packing.TwoClass.Uk 13 t =
      2 * t * D4Packing.TwoClass.Uk 12 t - D4Packing.TwoClass.Uk 11 t := rfl
  have u14 : D4Packing.TwoClass.Uk 14 t =
      2 * t * D4Packing.TwoClass.Uk 13 t - D4Packing.TwoClass.Uk 12 t := rfl
  have u15 : D4Packing.TwoClass.Uk 15 t =
      2 * t * D4Packing.TwoClass.Uk 14 t - D4Packing.TwoClass.Uk 13 t := rfl
  have u16 : D4Packing.TwoClass.Uk 16 t =
      2 * t * D4Packing.TwoClass.Uk 15 t - D4Packing.TwoClass.Uk 14 t := rfl
  have u17 : D4Packing.TwoClass.Uk 17 t =
      2 * t * D4Packing.TwoClass.Uk 16 t - D4Packing.TwoClass.Uk 15 t := rfl
  rw [sum_Icc_1_17]
  unfold m8P2 m8Base Zk hfun
  simp only [m8C, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0]
  push_cast
  ring

theorem m8P1_eq (t : ℝ) : m8P1 t = m8P2 t + m8Lam := by
  unfold m8P1 m8P2 m8Lam
  ring

theorem m8C_nonneg (k : ℕ) : 0 ≤ m8C k := by
  unfold m8C
  split <;> norm_num

/-- The step `Σ_{i<j} ũ(x_ij) = m` of Section D.1, for `ũ` the indicator of `t < −c_*`. -/
theorem pairSum_indicator (W : Fin 24 → E4) :
    pairSum (fun t => if t < -(87 / 100 : ℝ) then 1 else 0) W = (mStrong W : ℝ) := by
  unfold pairSum psum mStrong
  rw [Finset.card_filter]
  push_cast
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : i < j <;> by_cases h2 : inner ℝ (W i) (W j) < -(87 / 100 : ℝ) <;> simp [h1, h2]

theorem m8_bound : 276 * m8Base - 12 *
    (m8C 1 + m8C 2 + m8C 3 + m8C 4 + m8C 5 + m8C 6 + m8C 7 + m8C 8
    + m8C 9 + m8C 10 + m8C 11 + m8C 12 + m8C 13 + m8C 14 + m8C 15 + m8C 16 + m8C 17) - m8Lam * 8
    = 604549731 / 250000000 := by
  unfold m8Lam m8Base
  simp only [m8C]
  norm_num

/-- **The row `m ≤ 8` of the table of Appendix D.** A certificate gives `𝓕 ≥ 2.4181989` (the paper
prints `2.41`) when `m ≤ 8`. (For every `(4,24,318/625)` code; the certificate is proved in Lean.)
-/
theorem caseM8 : CaseM8 := by
  intro W hW hm
  have hu : pairSum (fun t => if t < -(87 / 100 : ℝ) then 1 else 0) W ≤ 8 := by
    rw [pairSum_indicator]
    exact_mod_cast hm
  have h := lem_onevar (318 / 625) W hW m8Lam (by unfold m8Lam; norm_num) 17 m8C
    (fun k _ _ => m8C_nonneg k) m8Base (fun t => if t < -(87 / 100 : ℝ) then 1 else 0) 8 hu ?_
  · rw [sum_Icc_1_17, m8_bound] at h
    norm_num at h ⊢
    linarith
  · intro t h1 h2
    by_cases ht : t < -(87 / 100 : ℝ)
    · have h3 := m8P1_nonneg t (by linarith) (by linarith)
      rw [m8P1_eq, m8P2_eq] at h3
      simp only [ht, ↓reduceIte]
      linarith
    · have h3 := m8P2_nonneg t (by linarith) (by linarith)
      rw [m8P2_eq] at h3
      simp only [ht, ↓reduceIte]
      linarith

end D4Packing.Bridge
