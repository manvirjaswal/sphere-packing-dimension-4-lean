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
import D4Packing.Bridge.BoxGrid

/-!
# The row `m = 12`, `Σ ≤ 3/10` of the table of Appendix D

The 132 boxes of item (c) of Section D.5 on the thirty intervals `[j/100, (j + 1)/100]` give
`𝓕 ≥ 1.1184144` for every `(4,24,318/625)` code with `m = 12`, `Σ ≤ 3/10` and the hypothesis of a
gap at `R² = 3/4`, from the check `BoxesCheck` and a gap for each box that uses one.
-/

namespace D4Packing.Bridge
open Finset
noncomputable section

theorem boxRaw_cap_nat : ∀ j < 30, ∀ k < 7,
    (boxRaw j k).capn * 100 ≤ 87 * (boxRaw j k).capd ∧ 0 < (boxRaw j k).capd := by
  decide

theorem boxRaw_cap_le (j k : ℕ) (hj : j < 30) (hk : k < 7) : (boxRaw j k).cap ≤ 87 / 100 := by
  obtain ⟨h1, h2⟩ := boxRaw_cap_nat j hj k hk
  have h3 : (0 : ℚ) < ((boxRaw j k).capd : ℚ) := by exact_mod_cast h2
  rw [BoxRaw.cap, div_le_div_iff₀ h3 (by norm_num)]
  exact_mod_cast h1

/-- **The row `m = 12`, `Σ ≤ 3/10` of the table of Appendix D.** For `Σ ≤ 3/10`, the boxes of item
(c) on the thirty intervals `[j/100, (j + 1)/100]`, `0 ≤ j < 30`, with gaps at `R² = 3/4` for the
boxes with `e > 0`, give `𝓕 ≥ 699009/625000 = 1.1184144` (the paper prints `1.11`). (For every
`(4,24,318/625)` code with `m = 12` that satisfies `FarAt (3/4)`; the boxes are checked by
`BoxesCheck`, and each gap `e > 0` of a box on `[j/100, (j + 1)/100]` is a hypothesis, at
`((j + 1)/100, 3/4)`.)
-/
theorem caseBox (hchk : BoxesCheck)
    (hgap : ∀ j k : ℕ, j < 30 → k < 7 → 4 * k ≤ j + 1 → (boxRaw j k).en ≠ 0 →
      IsGap (((boxRaw j k).e : ℚ) : ℝ) (((j : ℝ) + 1) / 100) (3 / 4))
    (W : Fin 24 → E4) (hW : IsCode (318 / 625) W) (hm : mStrong W = 12) (hfar : FarAt (3 / 4) W)
    (hS : SigmaW W ≤ 3 / 10) : (1.1184144 : ℝ) ≤ Fen W := by
  obtain ⟨P, hmono⟩ := exists_sorted_pairing hW hm
  have hS0 := SigmaW_nonneg hW
  have hpm1 : ∀ i, -1 ≤ P.p i := fun i => neg_one_le_inner (hW.unit _) (hW.unit _)
  -- the interval `[j/100, (j + 1)/100]` of `Σ`
  set j : ℕ := min 29 ⌊SigmaW W * 100⌋₊ with hj
  have hj29 : j ≤ 29 := min_le_left _ _
  have hjlo : (j : ℝ) / 100 ≤ SigmaW W := by
    have h1 : (j : ℝ) ≤ ((⌊SigmaW W * 100⌋₊ : ℕ) : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
    have h2 : ((⌊SigmaW W * 100⌋₊ : ℕ) : ℝ) ≤ SigmaW W * 100 := Nat.floor_le (by positivity)
    linarith
  have hjhi : SigmaW W ≤ ((j : ℝ) + 1) / 100 := by
    by_cases h : ⌊SigmaW W * 100⌋₊ ≤ 29
    · have e : j = ⌊SigmaW W * 100⌋₊ := min_eq_right h
      have h2 := Nat.lt_floor_add_one (SigmaW W * 100)
      rw [e]; linarith
    · have e : j = 29 := min_eq_left (by omega)
      rw [e]; norm_num; linarith
  -- the box on `ε₁₀ ∈ [k/50, (k + 1)/50]`, with `4k ≤ j + 1` as `2 ε₁₀ ≤ Σ`
  have hε10b : 1 + P.p 10 < 13 / 100 := by have := P.p_lt 10; linarith
  have hε10a : 0 ≤ 1 + P.p 10 := by have := hpm1 10; linarith
  set k : ℕ := ⌊(1 + P.p 10) * 50⌋₊ with hk
  have hk1 : (k : ℝ) ≤ (1 + P.p 10) * 50 := Nat.floor_le (by positivity)
  have hk2 : (1 + P.p 10) * 50 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk7 : k < 7 := by
    have : (k : ℝ) < 7 := by linarith
    exact_mod_cast this
  have hsum := sigma_eq_sum hW P
  have h2e : 2 * (1 + P.p 10) ≤ SigmaW W := by
    rw [hsum]
    have h11 : P.p 10 ≤ P.p 11 := hmono (by decide)
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin 12)), i ∉ ({10, 11} : Finset (Fin 12)) →
        0 ≤ 1 + P.p i :=
      fun i _ _ => by have := hpm1 i; linarith
    have h1 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({10, 11} : Finset (Fin 12))) hnn
    rw [Finset.sum_pair (by decide)] at h1
    linarith
  have h4k : 4 * k ≤ j + 1 := by
    have : ((4 * k : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hj30 : j < 30 := by omega
  have hbox := hchk j k hj30 hk7 h4k
  have hE : (((boxRaw j k).e : ℚ) : ℝ) ≤ Emean W := by
    by_cases h0 : (boxRaw j k).en = 0
    · have e0 : (((boxRaw j k).e : ℚ) : ℝ) = 0 := by simp [BoxRaw.e, h0]
      rw [e0]; exact Emean_nonneg hW
    · exact (gap_E (hgap j k hj30 hk7 h4k h0) hW hm hjhi hfar).le
  have h := box_grid_sound hW P hmono (boxRaw j k).mult (fun n _ _ => (boxRaw j k).z_nonneg n)
    (boxRaw j k).wE_nonneg (boxRaw j k).wlo_nonneg (boxRaw j k).whi_nonneg (boxRaw j k).ord_nonneg
    (boxRaw_cap_le j k hj30 hk7) hE (by push_cast; exact hjlo) (by push_cast; exact hjhi)
    (by push_cast; linarith)
    (by rw [Rat.cast_min]; push_cast; exact le_min (by linarith) hε10b.le) hbox
  norm_num at h ⊢
  linarith

end

end D4Packing.Bridge
