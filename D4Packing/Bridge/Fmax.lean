/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Bridge.LemmaD1
import D4Packing.Bridge.FmaxData

/-!
# The second statement of Lemma 5.6

For `a = 1003/2000` the numbers `c_0, c_1, …, c_9` of the data file `FmaxData` satisfy
`p̂ = c_0 − Σ_k c_k Z_k ≥ 𝓗/2` on `[−1, a]` and `552 c_0 + 24 Σ_k c_k < 17.83`; with the first
statement, every `(4,24,1003/2000)` code has `𝓕 < 17.83`. The positivity of `p̂ − 𝓗/2` is proved
in Lean from its Bernstein coefficients on subintervals, and nothing is assumed.
-/

namespace D4Packing.Bridge
open Finset

theorem sum_Icc_1_9 (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 9, f k = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  have hI : Finset.Icc 1 9 = ({1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset ℕ) := by decide
  rw [hI]
  simp [Finset.sum_insert]
  ring

/-- The polynomial `fmaxQ` of the data file is `p̂ − 𝓗/2`, written in powers of `t`. -/
theorem fmaxQ_eq (t : ℝ) :
    fmaxQ t = (fmaxC0 : ℝ) - ∑ k ∈ Finset.Icc 1 9, fmaxC k * Zk k t - hfun t / 2 := by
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
  rw [sum_Icc_1_9]
  unfold fmaxQ fmaxC0 Zk hfun
  simp only [fmaxC, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0]
  push_cast
  ring

theorem fmaxC_nonneg (k : ℕ) : 0 ≤ fmaxC k := by
  unfold fmaxC
  split <;> norm_num

/-- **Lemma 5.6, second statement.** For `a = 1003/2000` there are such numbers with `k_max = 9`
and `552 c_0 + 24 Σ_k c_k < 17.83`. (Such numbers: `c_0 ∈ ℚ` and `c_1, …, c_9 ≥ 0` with
`c_0 − Σ_k c_k Z_k ≥ 𝓗/2` on `[−1, a]`.) -/
theorem lem_fmax_second : ∃ (c0 : ℚ) (c : ℕ → ℝ), (∀ k, 1 ≤ k → k ≤ 9 → 0 ≤ c k) ∧
    (∀ t : ℝ, -1 ≤ t → t ≤ 1003 / 2000 →
      hfun t / 2 ≤ (c0 : ℝ) - ∑ k ∈ Finset.Icc 1 9, c k * Zk k t) ∧
    552 * (c0 : ℝ) + 24 * ∑ k ∈ Finset.Icc 1 9, c k < 17.83 := by
  refine ⟨fmaxC0, fmaxC, fun k _ _ => fmaxC_nonneg k, ?_, ?_⟩
  · intro t h1 h2
    have h := fmaxQ_nonneg t (by linarith) (by linarith)
    rw [fmaxQ_eq] at h
    linarith
  · rw [sum_Icc_1_9]
    unfold fmaxC0
    simp only [fmaxC]
    push_cast
    norm_num

/-- The two statements of Lemma 5.6 together, as the proof of Proposition 5.2 uses them: every
`(4,24,1003/2000)` code has `𝓕 < 17.83`. -/
theorem lem_fmax (W : Fin 24 → E4) (hW : IsCode (1003 / 2000) W) : Fen W < 17.83 := by
  obtain ⟨c0, c, hc, hp, hb⟩ := lem_fmax_second
  exact lt_of_le_of_lt (lem_fmax_first (1003 / 2000) (by norm_num) c0 9 c hc hp W hW) hb

end D4Packing.Bridge
