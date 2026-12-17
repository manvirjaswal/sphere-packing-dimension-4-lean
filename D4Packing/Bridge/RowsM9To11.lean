/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Bridge.GridTri
import D4Packing.Bridge.LemmaD5Statement
import D4Packing.Bridge.BoxDefs
import D4Packing.Bridge.Cuts
import D4Packing.Bridge.Cases

/-!
# The rows `m = 9, 10, 11` of the table of Appendix D

(D.3), with the first family of (D.2), and the rows `m = 9`, `10`, `11` of the table of
Appendix D: `𝓕 ≥ 1.5991602`, `1.4082434`, `1.0769207`, from the multipliers of `TriDefs` and the
checks `TriM9Check`, `TriM10Check`, `TriM11Check` of the grid test of Section D.6.
-/

namespace D4Packing.Bridge
open Finset

/-- **(D.3).** `𝓕 ≥ C₀ + m min_{p ∈ [−1, −c_*]} [r_𝖠(p) + (m − 1) Θ_𝖡(p) + n Θ_𝖢(p)] +`
`n(n − 1)/2 · min_{[−c_*, a]} r_𝖣`. (For `2 ≤ m ≤ 11` and the first family of (D.2) only, in the
form: if the minima give the bound `B` of `TriangleMin`, then `𝓕 ≥ B`.) -/
theorem triangle_case {W : Fin 24 → E4} (hW : IsCode (318 / 625) W) (T : ℕ) (kk : Fin T → ℕ)
    (vv ww : Fin T → ℝ) (hk : ∀ s, 1 ≤ kk s) (hw : ∀ s, 0 ≤ ww s) (B : ℝ)
    (hm1 : 2 ≤ mStrong W) (hm2 : mStrong W ≤ 11)
    (hchk : TriangleMin (mixR T kk ww fun _ => 1) (mixR T kk ww vv) (mixR T kk ww fun s => vv s ^ 2)
      (-(∑ s, ww s * (2 * (mStrong W : ℝ) + (24 - 2 * (mStrong W : ℝ)) * vv s ^ 2)))
      (mStrong W : ℝ) (24 - 2 * (mStrong W : ℝ)) B) : B ≤ Fen W := by
  obtain ⟨μ, ν, hT, hD, hB⟩ := hchk
  have h1 := mix_bound hW T kk vv ww hk hw
  have h2 := triangle_bound hW (mixR T kk ww fun _ => 1) (mixR T kk ww fun _ => 1) (mixR T kk ww vv)
    (mixR T kk ww fun s => vv s ^ 2) μ ν hm1 hm2 hT hD
  have e : (24 - 2 * (mStrong W : ℝ)) * (24 - 2 * (mStrong W : ℝ) - 1) / 2
      = (24 - 2 * (mStrong W : ℝ)) * (23 - 2 * (mStrong W : ℝ)) / 2 := by ring
  rw [e] at hB
  linarith

/-- (D.3) with rational multipliers and its minima bounded by the grid test of Section D.6 with
`ω = 8000`: `TriGridCheck` gives `𝓕 ≥ B`. -/
theorem triangle_case_grid {W : Fin 24 → E4} (hW : IsCode (318 / 625) W) {T : ℕ} {kk : Fin T → ℕ}
    {vv ww : Fin T → ℚ} (hk : ∀ s, 1 ≤ kk s) (hw : ∀ s, 0 ≤ ww s) {m n : ℕ} {B : ℚ}
    (hm : mStrong W = m) (hm1 : 2 ≤ m) (hm2 : m ≤ 11) (hn : n = 24 - 2 * m)
    (hchk : TriGridCheck T kk vv ww m n 8000 (-6960) 4071 B) : (B : ℝ) ≤ Fen W := by
  have hT := tri_grid_sound (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hchk
  have hn' : ((n : ℕ) : ℝ) = 24 - 2 * ((m : ℕ) : ℝ) := by
    rw [hn]; push_cast [Nat.cast_sub (by omega : 2 * m ≤ 24)]; ring
  rw [hn'] at hT
  refine triangle_case hW T kk (fun s => (vv s : ℝ)) (fun s => (ww s : ℝ)) hk
    (fun s => by exact_mod_cast hw s) _ (by omega) (by omega) ?_
  rw [hm]
  exact hT

/-- **The row `m = 9` of the table of Appendix D.** With certified multipliers, (D.3) gives
`𝓕 ≥ 1.5991602` for `m = 9`. (From the check `TriM9Check`.) -/
theorem caseM9 (hchk : TriM9Check) : CaseM9 := by
  intro W hW hm
  have hk : ∀ s, 1 ≤ tri9K s := by decide
  have hw : ∀ s, 0 ≤ tri9W s := by
    intro s; fin_cases s <;> simp [tri9W] <;> norm_num
  have h := triangle_case_grid hW hk hw hm (by norm_num) (by norm_num) (by norm_num) hchk
  norm_num at h ⊢
  linarith

/-- **The row `m = 10` of the table of Appendix D.** With certified multipliers, (D.3) gives
`𝓕 ≥ 1.4082434` for `m = 10`. (From the check `TriM10Check`.) -/
theorem caseM10 (hchk : TriM10Check) : CaseM10 := by
  intro W hW hm
  have hk : ∀ s, 1 ≤ tri10K s := by decide
  have hw : ∀ s, 0 ≤ tri10W s := by
    intro s; fin_cases s <;> simp [tri10W] <;> norm_num
  have h := triangle_case_grid hW hk hw hm (by norm_num) (by norm_num) (by norm_num) hchk
  norm_num at h ⊢
  linarith

/-- **The row `m = 11` of the table of Appendix D.** With certified multipliers, (D.3) gives
`𝓕 ≥ 1.0769207` for `m = 11`. (From the check `TriM11Check`.) -/
theorem caseM11 (hchk : TriM11Check) : CaseM11 := by
  intro W hW hm
  have hk : ∀ s, 1 ≤ tri11K s := by decide
  have hw : ∀ s, 0 ≤ tri11W s := by
    intro s; fin_cases s <;> simp [tri11W] <;> norm_num
  have h := triangle_case_grid hW hk hw hm (by norm_num) (by norm_num) (by norm_num) hchk
  norm_num at h ⊢
  linarith

end D4Packing.Bridge
