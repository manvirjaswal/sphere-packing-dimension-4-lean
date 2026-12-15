/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.Ineq25Constants

/-!
# The part of `𝓡_*` with `Z_j` in the certificate package

On `0 ≤ B < 1`, the certificate package's polynomial `radial(j)` in `B` is at most `10²²` times
`Z_j (B²P_w(1−B) − Bʲ)/(1−B)`, less `ε₂` for `j = 0`: the part of the coefficient of
`S_j(r)(2ξ/(2+B))ʲ/(j+1)` in `𝓡_*` with `Z_j`.
-/

namespace D4Packing.Scalar

open D4Packing.CellBounds Real Finset Dep D4Packing.PackingBounds

theorem bin_eq_choose (n k : ℕ) : Dep.bin n k = n.choose k := binN_eq n k

theorem evZ_series (cs x y : List ℤ) (t : ℝ) :
    evZ (Dep.series cs x y) t = ∑ i ∈ range cs.length,
      (coef cs i : ℝ) * ((cs.length - 1).choose
          i : ℝ) * evZ x t ^ i * (evZ y t - evZ x t) ^ (cs.length - 1 - i) := by
  unfold Dep.series
  rw [evZ_foldl_padd, List.map_map, lsum_range, evZ_nil, zero_add]
  apply sum_congr rfl
  intro i _
  simp only [Function.comp, evZ_psmul, evZ_pmul, evZ_ppow, evZ_padd, bin_eq_choose]
  push_cast
  ring

theorem ev_pwB (t : ℝ) : evZ Dep.pwB t = 10 ^ 6 * bern coW (1 - t) := by
  unfold Dep.pwB bern
  rw [evZ_series, co45_eq, mul_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [evZ_padd, evZ_psmul, Dep.pC, Dep.pX, evZ_cons, evZ_nil, coef]
  push_cast
  ring

theorem co0_eq : Dep.co45.headD 0 = 1000000 := rfl

/-- The certificate package's `radial(j)` is at most `10²²` times the part of the coefficient in
`𝓡_*` with `Z_j`. -/
theorem ev_radial_le (j : ℕ) (hj : j ≤ 42) {B : ℝ} (hB0 : 0 ≤ B) (hB1 : B < 1) :
    evZ (Dep.radial 42 j) B ≤ (Dep.Sc : ℝ) * ((Acst - 8) / (8 * π) * cR j *
      ((B ^ 2 * bern coW (1 - B) - B ^ j) / (1 - B)) - if j = 0 then (eps2Q : ℝ) else 0) := by
  have hB : 0 < 1 - B := by linarith
  set num := padd (pmul (pmon 2) pwB) (psmul (-(Dep.co45.headD 0)) (pmon j)) with hnum
  have evnum : ∀ t : ℝ, evZ num t = 10 ^ 6 * (t ^ 2 * bern coW (1 - t) - t ^ j) := by
    intro t
    rw [hnum, evZ_padd, evZ_pmul, evZ_pmon, ev_pwB, evZ_psmul, evZ_pmon, co0_eq]
    push_cast; ring
  have hnum1 : evZ num 1 = 0 := by rw [evnum]; simp [Pw_zero]
  have hf := evZ_divOneSubX B num hnum1
  set κ : ℝ := (Dep.Sc : ℝ) * ((Acst - 8) / (8 * π) * cR j) / 10 ^ 6 with hκ
  have hg : ∀ b : ℤ, ((Dep.lowerZ ((b : ℚ) / (Dep.co45.headD 0) *
      Dep.cap j (if (0 : ℚ) ≤ (b : ℚ) then Dep.pi1 else Dep.pi0)) : ℤ) : ℝ) ≤ κ * b := by
    intro b
    have h1 := lowerZ_le ((b : ℚ) / (Dep.co45.headD 0) * Dep.cap j
        (if (0 : ℚ) ≤ (b : ℚ) then Dep.pi1 else Dep.pi0))
    refine h1.trans ?_
    rw [co0_eq, hκ]
    have hS : (0 : ℝ) ≤ (Dep.Sc : ℝ) := by rw [Sc_real]; positivity
    push_cast
    split_ifs with hb
    · have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
      have := cap_pi1_le j (by omega)
      have : (b : ℝ) / 1000000 * ((Dep.cap j Dep.pi1 : ℚ) : ℝ) ≤ (b : ℝ) / 1000000 * ((Acst - 8) /
          (8 * π) * cR j) :=
        mul_le_mul_of_nonneg_left this (by positivity)
      calc (Dep.Sc : ℝ) * ((b : ℝ) / 1000000 * ((Dep.cap j Dep.pi1 : ℚ) : ℝ))
          ≤ (Dep.Sc : ℝ) * ((b : ℝ) / 1000000 *
              ((Acst - 8) / (8 * π) * cR j)) := mul_le_mul_of_nonneg_left this hS
        _ = _ := by ring
    · have hb' : (b : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (not_le.mp hb))
      have := le_cap_pi0 j (by omega)
      have : (b : ℝ) / 1000000 * ((Dep.cap j Dep.pi0 : ℚ) : ℝ) ≤ (b : ℝ) / 1000000 * ((Acst - 8) /
          (8 * π) * cR j) :=
        mul_le_mul_of_nonpos_left this (by linarith)
      calc (Dep.Sc : ℝ) * ((b : ℝ) / 1000000 * ((Dep.cap j Dep.pi0 : ℚ) : ℝ))
          ≤ (Dep.Sc : ℝ) * ((b : ℝ) / 1000000 *
              ((Acst - 8) / (8 * π) * cR j)) := mul_le_mul_of_nonneg_left this hS
        _ = _ := by ring
  have hz : evZ ((divOneSubX num).map fun b : ℤ => Dep.lowerZ ((b : ℚ) / (Dep.co45.headD 0) *
      Dep.cap j (if (0 : ℚ) ≤ (b : ℚ) then Dep.pi1 else Dep.pi0))) B ≤ κ * evZ (divOneSubX num) B :=
    evZ_map_le _ κ hg hB0 _
  have hcoe : (do let a ← divOneSubX num; pure (a : ℚ) : List ℚ) = (divOneSubX num).map (fun a :
      ℤ => (a : ℚ)) := by
    induction (divOneSubX num) with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons] at ih ⊢; rw [← ih]; rfl
  have hzv : κ * evZ (divOneSubX num) B = (Dep.Sc : ℝ) * ((Acst - 8) / (8 * π) * cR j *
      ((B ^ 2 * bern coW (1 - B) - B ^ j) / (1 - B))) := by
    have : evZ (divOneSubX num) B = evZ num B / (1 - B) := by
      rw [← hf]; field_simp
    rw [this, evnum, hκ]; field_simp
  unfold Dep.radial
  simp only
  rw [← hnum, hcoe]
  simp only [List.map_map, Function.comp_def]
  split_ifs with h0
  · subst h0
    rw [evZ_padd]
    simp only [Dep.pC, evZ_cons, evZ_nil, mul_zero, add_zero]
    have hl := le_upperZ eps2Q
    have he : (4 * ((42 : ℕ) + 2 : ℚ) / 6 * Dep.T23 ^ (42 + 1) /
      (1 - Dep.T23 * ((42 : ℕ) + 3 : ℚ) / ((42 : ℕ) + 2 : ℚ))) = eps2Q := by
      unfold Dep.T23 eps2Q; norm_num
    rw [he]
    push_cast
    linarith [hz, hzv]
  · linarith [hz, hzv]

end D4Packing.Scalar
