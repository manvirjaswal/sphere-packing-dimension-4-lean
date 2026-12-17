/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Flags.Scalar.LemmaA4J
import D4Packing.Flags.Scalar.PiBounds
import D4Packing.Flags.Scalar.IntegralTestValues
import D4Packing.Flags.Scalar.LemmaA2

/-!
# The constants of the certificate package

The certificate package computes `Z_j` and `α_ij` as `cap(j, p)` and `angular(i, j, p)` at a
rational `p` in place of `π`. Here, by kernel reduction, `cap(j, p) = (A−8)cⱼ/(8p)` and
`angular(i, j, p) = 6A α'_ij/p²` with `α'_ij = π² α_ij/(6A)`, for `i + j ≤ 42`; so
`cap(j, π₊) ≤ Z_j ≤ cap(j, π₋)`. With the bounds of the roundings to multiples of `10⁻²²`, these
show in the next files that the certificate package's coefficients, scaled by `10²²`, are at most
the exact ones, as Appendix A.5 requires.
-/

namespace D4Packing.Scalar

open D4Packing.CellBounds Real Finset Dep D4Packing.PackingBounds

/-! ## Finite checks (kernel) -/

theorem chkCap : (List.range 43).all (fun j => Dep.cap j 1 == cQ j * (Dep.A45 - 8) / 8) = true := by
  decide +kernel

theorem chkAng : (List.range 43).all (fun i => (List.range (43 - i)).all fun j =>
    Dep.angular i j 1 == 6 * Dep.A45 * alphaQ i j) = true := by
  decide +kernel

theorem co45_eq : Dep.co45 = coW := rfl

theorem A45_eq : ((Dep.A45 : ℚ) : ℝ) = Acst := by
  rw [show Acst = 1179 / 100 from rfl]; unfold Dep.A45; push_cast; ring

theorem pi0_pos : (0 : ℝ) < ((Dep.pi0 : ℚ) : ℝ) := by unfold Dep.pi0; push_cast; norm_num

/-! ## Rounding -/

theorem Sc_real : ((Dep.Sc : ℤ) : ℝ) = 10 ^ 22 := by unfold Dep.Sc; push_cast; ring

theorem lowerZ_le (q : ℚ) : (Dep.lowerZ q : ℝ) ≤ (Dep.Sc : ℝ) * q := by
  have h := Int.floor_le (q * (Dep.Sc : ℚ))
  have h' : ((⌊q * (Dep.Sc : ℚ)⌋ : ℤ) : ℝ) ≤ ((q * (Dep.Sc : ℚ) : ℚ) : ℝ) := by exact_mod_cast h
  unfold Dep.lowerZ
  push_cast at h' ⊢
  linarith

theorem le_upperZ (q : ℚ) : (Dep.Sc : ℝ) * q ≤ (Dep.upperZ q : ℝ) := by
  have := lowerZ_le (-q)
  unfold Dep.upperZ
  push_cast at this ⊢
  linarith

theorem fdiv_le (c m : ℤ) (hm : 0 < m) : (Int.fdiv c m : ℝ) ≤ (c : ℝ) / m := by
  rw [Int.fdiv_eq_ediv, ite_eq_left (Or.inl hm.le), sub_zero, le_div_iff₀ (by exact_mod_cast hm)]
  have := Int.ediv_mul_le c hm.ne'
  exact_mod_cast this

/-! ## The constants as real numbers -/

theorem cap_real (j : ℕ) (hj : j < 43) (p : ℚ) (hp : p ≠ 0) :
    ((Dep.cap j p : ℚ) : ℝ) = (Acst - 8) / (8 * (p : ℝ)) * cR j := by
  have h := chkCap
  rw [List.all_eq_true] at h
  have h1 := h j (List.mem_range.mpr hj)
  simp only [beq_iff_eq] at h1
  have e : Dep.cap j p = Dep.cap j 1 / p := by unfold Dep.cap; field_simp
  rw [e, h1, ← cQ_eq, ← A45_eq]
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  push_cast
  field_simp

theorem angular_real (i j : ℕ) (hij : i + j < 43) (p : ℚ) (hp : p ≠ 0) :
    ((Dep.angular i j p : ℚ) : ℝ) = 6 * Acst / (p : ℝ) ^ 2 * (alphaQ i j : ℝ) := by
  have h := chkAng
  rw [List.all_eq_true] at h
  have h1 := h i (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h1
  have h2 := h1 j (List.mem_range.mpr (by omega))
  simp only [beq_iff_eq] at h2
  have e : Dep.angular i j p = Dep.angular i j 1 / p ^ 2 := by unfold Dep.angular; field_simp
  rw [e, h2, ← A45_eq]
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  push_cast
  field_simp

theorem pi1_ne : Dep.pi1 ≠ 0 := by unfold Dep.pi1 Dep.pi0; norm_num
theorem pi0_ne : Dep.pi0 ≠ 0 := by unfold Dep.pi0; norm_num

theorem Acst_gt8 : (8 : ℝ) < Acst := by rw [show Acst = 1179 / 100 from rfl]; norm_num

theorem cR_nonneg' (j : ℕ) : 0 ≤ cR j := by
  unfold cR; apply prod_nonneg; intro k _; positivity

theorem cap_pi1_le (j : ℕ) (hj : j < 43) :
    ((Dep.cap j Dep.pi1 : ℚ) : ℝ) ≤ (Acst - 8) / (8 * π) * cR j := by
  rw [cap_real j hj _ pi1_ne]
  apply mul_le_mul_of_nonneg_right _ (cR_nonneg' j)
  apply div_le_div_of_nonneg_left (by linarith [Acst_gt8]) (by positivity)
  linarith [lt_pi1]

theorem le_cap_pi0 (j : ℕ) (hj : j < 43) :
    (Acst - 8) / (8 * π) * cR j ≤ ((Dep.cap j Dep.pi0 : ℚ) : ℝ) := by
  rw [cap_real j hj _ pi0_ne]
  apply mul_le_mul_of_nonneg_right _ (cR_nonneg' j)
  apply div_le_div_of_nonneg_left (by linarith [Acst_gt8]) (by linarith [pi0_pos])
  linarith [pi0_lt]

theorem chkAlpha : (List.range 43).all (fun i => (List.range (43 - i)).all fun j =>
    decide (0 ≤ alphaQ i j)) = true := by
  decide +kernel

theorem alphaQ_nonneg (i j : ℕ) (hij : i + j < 43) : (0 : ℝ) ≤ alphaQ i j := by
  have h := chkAlpha
  rw [List.all_eq_true] at h
  have h1 := h i (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h1
  have h2 := h1 j (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq] at h2
  exact_mod_cast h2

end D4Packing.Scalar
