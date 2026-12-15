/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib
import D4Packing.Bridge.GridCell
import D4Packing.Bridge.TriDefs

/-!
# The grid test of the minima of (D.3)

The minima of (D.3) are checked on a grid of width `1/ω` (Section D.6, "Bounds on 𝓕"): the range
of `y` for given cells of `p` and `x` is enclosed by integer arithmetic (`Compat`), and each
residual is bounded below on each cell by the grid bound. `TriGridCheck` is this finite test, and
`tri_grid_sound` proves that it gives the minima of (D.3) in the form `TriangleMin`.
-/

namespace D4Packing.Bridge
open Polynomial Finset
noncomputable section
open Classical

/-! ### The polynomials -/

/-- `𝓗` as a polynomial with rational coefficients. -/
def hP : ℚ[X] := C (4096 / 81) * ((X + 1) * (X + C (1 / 2)) * X * (X - C (1 / 2))) ^ 2

theorem hP_eval (t : ℝ) : (toR hP).eval t = hfun t := by
  unfold toR hP hfun
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub,
    map_C, map_X, Polynomial.map_one, eval_mul, eval_pow, eval_add, eval_sub, eval_C, eval_X,
    eval_one, eq_ratCast]
  norm_num

theorem Uk_eq_eval (t : ℝ) :
    ∀ k : ℕ, D4Packing.TwoClass.Uk k t = (Chebyshev.U ℝ (k : ℤ)).eval t ∧
        D4Packing.TwoClass.Uk (k + 1) t = (Chebyshev.U ℝ ((k : ℤ) + 1)).eval t
  | 0 => by
    refine ⟨?_, ?_⟩
    · show (1 : ℝ) = _
      simp
    · show 2 * t = _
      simp
  | k + 1 => by
    obtain ⟨h0, h1⟩ := Uk_eq_eval t k
    refine ⟨by push_cast; exact h1, ?_⟩
    show 2 * t * D4Packing.TwoClass.Uk (k + 1) t - D4Packing.TwoClass.Uk k t = _
    have e : (((k + 1 : ℕ) : ℤ) + 1) = (k : ℤ) + 2 := by push_cast; ring
    rw [e, Chebyshev.U_add_two, h0, h1]
    simp

/-- The residual `𝓗 − 2 Σ_s w_s c_s Z_{k_s}` (`mixR`) as a polynomial with rational coefficients. -/
def mixP (T : ℕ) (kk : Fin T → ℕ) (ww cc : Fin T → ℚ) : ℚ[X] :=
  hP - C 2 * ∑ s, C (ww s * cc s / ((kk s : ℚ) + 1)) * Chebyshev.U ℚ (kk s : ℤ)

theorem mixP_eval (T : ℕ) (kk : Fin T → ℕ) (ww cc : Fin T → ℚ) (t : ℝ) :
    (toR (mixP T kk ww cc)).eval t = mixR T kk (fun s => (ww s : ℝ)) (fun s => (cc s : ℝ)) t := by
  have h1 : toR (mixP T kk ww cc) =
      toR hP - C 2 * ∑ s, C ((ww s : ℝ) * (cc s : ℝ) / ((kk s : ℝ) + 1))
      * Chebyshev.U ℝ (kk s : ℤ) := by
    unfold toR mixP
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_sum]
    congr 1
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [Polynomial.map_mul, map_C, Chebyshev.map_U, eq_ratCast]
      push_cast
      rfl
  rw [h1, eval_sub, hP_eval, eval_mul, eval_C, eval_finsetSum]
  unfold mixR
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [eval_mul, eval_C, ← (Uk_eq_eval t (kk s)).1]
  unfold Zk
  ring

/-! ### The enclosure of y -/

/-- A lower bound for `D² x²` on the cell `[X/D, (X + 1)/D]` of `x`. -/
def qCell (X : ℤ) : ℤ := if X ≤ 0 ∧ 0 ≤ X + 1 then 0 else min (X ^ 2) ((X + 1) ^ 2)

/-- An upper bound for `D⁴ (1 − p²)(1 − x²)` on the cells `pp` of `p ≤ 0` and `X` of `x`. -/
def radT (D pp X : ℤ) : ℤ := (D ^ 2 - (pp + 1) ^ 2) * (D ^ 2 - qCell X)

/-- A lower bound for `D² p x` on the two cells. -/
def qMin (pp X : ℤ) : ℤ := min (pp * (X + 1)) ((pp + 1) * (X + 1))

/-- An upper bound for `D² p x` on the two cells. -/
def qMax (pp X : ℤ) : ℤ := max (pp * X) ((pp + 1) * X)

/-- The cell `Y` of `y` is not excluded by `(y − px)² ≤ (1 − p²)(1 − x²)` on the cells `pp` of `p`
and `X` of `x`: neither `D² y < D² px − √rad` nor `D² y > D² px + √rad` on the whole cell. -/
def Compat (D pp X Y : ℤ) : Prop :=
  ¬ (0 ≤ qMin pp X - (Y + 1) * D ∧ radT D pp X ≤ (qMin pp X - (Y + 1) * D) ^ 2) ∧
  ¬ (0 < Y * D - qMax pp X ∧ radT D pp X < (Y * D - qMax pp X) ^ 2)

theorem qCell_le_sq (X : ℤ) {Xr : ℝ} (ha : (X : ℝ) ≤ Xr) (hb : Xr ≤ (X : ℝ) + 1) :
    (qCell X : ℝ) ≤ Xr ^ 2 := by
  unfold qCell
  split_ifs with h
  · simpa using sq_nonneg Xr
  · have h' : 1 ≤ X ∨ X + 1 ≤ -1 := by
      by_contra hc
      apply h
      constructor <;> omega
    rcases h' with h1 | h1
    · have h1r : (1 : ℝ) ≤ X := by exact_mod_cast h1
      have :
          ((min (X ^ 2) ((X + 1) ^ 2) : ℤ) : ℝ) ≤ (X : ℝ) ^ 2 := by exact_mod_cast min_le_left _ _
      nlinarith
    · have h1r : (X : ℝ) + 1 ≤ -1 := by exact_mod_cast h1
      have : ((min (X ^ 2) ((X + 1) ^ 2) : ℤ) : ℝ) ≤
          ((X : ℝ) + 1) ^ 2 := by exact_mod_cast min_le_right _ _
      nlinarith

theorem qCell_le_D {D X : ℤ} (hD : 0 < D) (h1 : -D ≤ X) (h2 : X + 1 ≤ D) :
    (qCell X : ℝ) ≤ (D : ℝ) ^ 2 := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have h1r : -(D : ℝ) ≤ X := by exact_mod_cast h1
  have h2r : (X : ℝ) + 1 ≤ D := by exact_mod_cast h2
  unfold qCell
  split_ifs with h
  · simpa using sq_nonneg (D : ℝ)
  · have : ((min (X ^ 2) ((X + 1) ^ 2) : ℤ) : ℝ) ≤ (X : ℝ) ^ 2 := by exact_mod_cast min_le_left _ _
    nlinarith

/-- The enclosure of `y` is sound: scaled reals `P = Dp ∈ [pp, pp + 1]` with `P ≤ 0`,
`Xr = Dx ∈ [X, X + 1]` and `Yr = Dy ∈ [Y, Y + 1)` with `(y − px)² ≤ (1 − p²)(1 − x²)` have
compatible cells. -/
theorem compat_sound {D pp X Y : ℤ} (hD : 0 < D) (hX1 : -D ≤ X) (hX2 : X + 1 ≤ D) (hpp : pp + 1 ≤ 0)
    {P Xr Yr : ℝ} (hP0 : -(D : ℝ) ≤ P) (hP1 : (pp : ℝ) ≤ P) (hP2 : P ≤ (pp : ℝ) + 1)
    (hXa : (X : ℝ) ≤ Xr) (hXb : Xr ≤ (X : ℝ) + 1) (hYa : (Y : ℝ) ≤ Yr) (hYb : Yr < (Y : ℝ) + 1)
    (hG : (Yr * D - P * Xr) ^ 2 ≤ ((D : ℝ) ^ 2 - P ^ 2) * ((D : ℝ) ^ 2 - Xr ^ 2)) :
    Compat D pp X Y := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hppr : (pp : ℝ) + 1 ≤ 0 := by exact_mod_cast hpp
  have hPn : P ≤ 0 := hP2.trans hppr
  have hq := qCell_le_sq X hXa hXb
  have hqD := qCell_le_D hD hX1 hX2
  have hA0 : 0 ≤ (D : ℝ) ^ 2 - P ^ 2 := by nlinarith
  have hAA : (D : ℝ) ^ 2 - P ^ 2 ≤ (D : ℝ) ^ 2 - ((pp : ℝ) + 1) ^ 2 := by nlinarith
  have hBB : (D : ℝ) ^ 2 - Xr ^ 2 ≤ (D : ℝ) ^ 2 - (qCell X : ℝ) := by linarith
  have hB0 : 0 ≤ (D : ℝ) ^ 2 - (qCell X : ℝ) := by linarith
  have hrad : (Yr * D - P * Xr) ^ 2 ≤ (radT D pp X : ℝ) := by
    have e :
        (radT D pp X : ℝ) = ((D : ℝ) ^ 2 - ((pp : ℝ) + 1) ^ 2) * ((D : ℝ) ^ 2 - (qCell X : ℝ)) := by
      unfold radT; push_cast; ring
    rw [e]
    calc (Yr * D - P * Xr) ^ 2 ≤ ((D : ℝ) ^ 2 - P ^ 2) * ((D : ℝ) ^ 2 - Xr ^ 2) := hG
      _ ≤ ((D : ℝ) ^ 2 - P ^ 2) * ((D : ℝ) ^ 2 - (qCell X : ℝ)) := mul_le_mul_of_nonneg_left hBB hA0
      _ ≤ _ := mul_le_mul_of_nonneg_right hAA hB0
  have hmin : (qMin pp X : ℝ) ≤ P * Xr := by
    have h1 : P * ((X : ℝ) + 1) ≤ P * Xr := by nlinarith
    have h2 : (qMin pp X : ℝ) ≤ P * ((X : ℝ) + 1) := by
      rcases le_total 0 ((X : ℝ) + 1) with hs | hs
      · have : (qMin pp X : ℝ) ≤ (pp : ℝ) * ((X : ℝ) + 1) := by
          unfold qMin; exact_mod_cast min_le_left _ _
        nlinarith
      · have : (qMin pp X : ℝ) ≤ ((pp : ℝ) + 1) * ((X : ℝ) + 1) := by
          unfold qMin; exact_mod_cast min_le_right _ _
        nlinarith
    linarith
  have hmax : P * Xr ≤ (qMax pp X : ℝ) := by
    have h1 : P * Xr ≤ P * (X : ℝ) := by nlinarith
    have h2 : P * (X : ℝ) ≤ (qMax pp X : ℝ) := by
      rcases le_total 0 (X : ℝ) with hs | hs
      · have : ((pp : ℝ) + 1) * (X : ℝ) ≤ (qMax pp X : ℝ) := by
          unfold qMax; exact_mod_cast le_max_right _ _
        nlinarith
      · have : (pp : ℝ) * (X : ℝ) ≤ (qMax pp X : ℝ) := by
          unfold qMax; exact_mod_cast le_max_left _ _
        nlinarith
    linarith
  constructor
  · rintro ⟨h1, h2⟩
    have h1r : (0 : ℝ) ≤ (qMin pp X : ℝ) - ((Y : ℝ) + 1) * D := by exact_mod_cast h1
    have h2r : (radT D pp X : ℝ) ≤ ((qMin pp X : ℝ) - ((Y : ℝ) + 1) * D) ^ 2 := by exact_mod_cast h2
    have h3 : Yr * D < ((Y : ℝ) + 1) * D := mul_lt_mul_of_pos_right hYb hDr
    have h4 : (qMin pp X : ℝ) - ((Y : ℝ) + 1) * D < P * Xr - Yr * D := by linarith
    have h5 : ((qMin pp X : ℝ) - ((Y : ℝ) + 1) * D) ^ 2 < (P * Xr - Yr * D) ^ 2 := by nlinarith
    nlinarith
  · rintro ⟨h1, h2⟩
    have h1r : (0 : ℝ) < (Y : ℝ) * D - (qMax pp X : ℝ) := by exact_mod_cast h1
    have h2r : (radT D pp X : ℝ) < ((Y : ℝ) * D - (qMax pp X : ℝ)) ^ 2 := by exact_mod_cast h2
    have h3 : (Y : ℝ) * D ≤ Yr * D := mul_le_mul_of_nonneg_right hYa hDr.le
    have h4 : (Y : ℝ) * D - (qMax pp X : ℝ) ≤ Yr * D - P * Xr := by linarith
    have h5 : ((Y : ℝ) * D - (qMax pp X : ℝ)) ^ 2 ≤ (Yr * D - P * Xr) ^ 2 := by nlinarith
    linarith

/-- The cell of a real `x ∈ [pd/D, ad/D)`. -/
theorem cell_x {D pd ad : ℤ} (hD : 0 < D) {x : ℝ} (h1 : (pd : ℝ) / D ≤ x) (h2 : x < (ad : ℝ) / D) :
    ∃ X : ℤ, pd ≤ X ∧ X < ad ∧ (X : ℝ) ≤ x * D ∧ x * D < (X : ℝ) + 1 := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨⌊x * D⌋, ?_, ?_, Int.floor_le _, Int.lt_floor_add_one _⟩
  · apply Int.le_floor.mpr
    rwa [div_le_iff₀ hDr] at h1
  · apply Int.floor_lt.mpr
    rwa [lt_div_iff₀ hDr] at h2

/-- The cell of a real `p ∈ [−1, pd/D]`. -/
theorem cell_p {D pd : ℤ} (hD : 0 < D) (hpd : -D < pd) {p : ℝ} (h1 : -1 ≤ p)
    (h2 : p ≤ (pd : ℝ) / D) :
    ∃ pp : ℤ, -D ≤ pp ∧ pp < pd ∧ (pp : ℝ) ≤ p * D ∧ p * D ≤ (pp : ℝ) + 1 := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have h2' : p * D ≤ pd := by rwa [le_div_iff₀ hDr] at h2
  have hc1 : ⌈p * D⌉ ≤ pd := Int.ceil_le.mpr h2'
  have hc2 : ((⌈p * D⌉ : ℤ) : ℝ) < p * D + 1 := Int.ceil_lt_add_one _
  have hc3 : p * D ≤ ((⌈p * D⌉ : ℤ) : ℝ) := Int.le_ceil _
  refine ⟨max (-D) (⌈p * D⌉ - 1), le_max_left _ _, max_lt hpd (by omega), ?_, ?_⟩
  · rw [Int.cast_max]
    apply max_le
    · push_cast; nlinarith
    · push_cast; linarith
  · have h0 : (⌈p * D⌉ - 1 : ℤ) ≤ max (-D) (⌈p * D⌉ - 1) := le_max_right _ _
    have h3 : ((⌈p * D⌉ - 1 : ℤ) : ℝ) ≤ ((max (-D) (⌈p * D⌉ - 1) : ℤ) : ℝ) := Int.cast_le.mpr h0
    rw [Int.cast_sub, Int.cast_one] at h3
    linarith

/-! ### The finite test and what it gives -/

/-- The grid test of Section D.6 for the minima of (D.3), with the terms `w_s ‖F_𝖬 + v_s F_𝖴‖²`
of degrees `k_s`, `m` nearly antipodal pairs, `n` unmatched points, grid width `1/D`, `pd = −c_* D`,
`ad = ⌈aD⌉` and bound `B`: the residuals `g_𝖠 = g_𝖡 = 𝓗 − 2 Σ_s w_s Z_{k_s}`,
`g_𝖢 = 𝓗 − 2 Σ_s w_s v_s Z_{k_s}` and `g_𝖣 = 𝓗 − 2 Σ_s w_s v_s² Z_{k_s}` have Chebyshev bounds
`M_𝖠, M_𝖢, M_𝖣` for their second derivatives, with lower values `lowA`, `lowC`, `lowD` on the
cells (`cellLow`), such that for every cell `pp` of `p ∈ [−1, −c_*]`, all cells `X, Y` and
`X′, Y′` of `[−c_*, a]` with `Y` compatible with `(pp, X)` and `Y′` with `(pp, X′)`, and every
cell `Z` of `[−c_*, a]`,
`B ≤ C₀ + (m [lowA(pp) + (m − 1)(lowA(X) + lowA(Y)) + n(lowC(X′) + lowC(Y′))] +`
`n(n − 1)/2 · lowD(Z))/10⁹`, where `C₀ = −Σ_s w_s (2m + n v_s²)`. -/
def TriGridCheck (T : ℕ) (kk : Fin T → ℕ) (vv ww : Fin T → ℚ) (m n : ℕ) (D pd ad : ℤ)
    (B : ℚ) : Prop :=
  ∃ MA MC MD : ℚ,
    ChebBound (mixP T kk ww fun _ => 1) MA ∧ ChebBound (mixP T kk ww vv) MC ∧
    ChebBound (mixP T kk ww fun s => vv s ^ 2) MD ∧
    ∀ pp X Y X' Y' Z : ℤ, -D ≤ pp → pp < pd → pd ≤ X → X < ad → pd ≤ Y → Y < ad →
      pd ≤ X' → X' < ad →
      pd ≤ Y' → Y' < ad → pd ≤ Z → Z < ad → Compat D pp X Y → Compat D pp X' Y' →
      B ≤ -(∑ s, ww s * (2 * (m : ℚ) + (n : ℚ) * vv s ^ 2))
        + ((m : ℚ) * ((cellLow (mixP T kk ww fun _ => 1) MA D pp : ℚ)
              + ((m : ℚ) - 1) * ((cellLow (mixP T kk ww fun _ => 1) MA D X : ℚ)
                + (cellLow (mixP T kk ww fun _ => 1) MA D Y : ℚ))
              + (n : ℚ) * ((cellLow (mixP T kk ww vv) MC D X' : ℚ) +
                  (cellLow (mixP T kk ww vv) MC D Y' : ℚ)))
            + (n : ℚ) * ((n : ℚ) - 1) / 2 *
                (cellLow (mixP T kk ww fun s => vv s ^ 2) MD D Z : ℚ)) / 10 ^ 9

/-- The grid test is sound: `TriGridCheck` gives the minima of (D.3) in the form `TriangleMin`. -/
theorem tri_grid_sound {T : ℕ} {kk : Fin T → ℕ} {vv ww : Fin T → ℚ} {m n : ℕ} {D pd ad : ℤ} {B : ℚ}
    (hm : 1 ≤ m) (hD : 0 < D) (hpd : (pd : ℝ) / D = -(87 / 100)) (hpd1 : -D < pd) (hpd0 : pd ≤ 0)
    (had : (318 / 625 : ℝ) < (ad : ℝ) / D) (hadD : ad ≤ D) (hpa : pd < ad)
    (h : TriGridCheck T kk vv ww m n D pd ad B) :
    TriangleMin (mixR T kk (fun s => (ww s : ℝ)) fun _ => 1)
      (mixR T kk (fun s => (ww s : ℝ)) fun s => (vv s : ℝ))
      (mixR T kk (fun s => (ww s : ℝ)) fun s => (vv s : ℝ) ^ 2)
      (-(∑ s, (ww s : ℝ) * (2 * (m : ℝ) + (n : ℝ) * (vv s : ℝ) ^ 2))) m n B := by
  obtain ⟨MA, MC, MD, hA, hC, hDD, hall⟩ := h
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  set PA := mixP T kk ww fun _ => 1 with hPA
  set PC := mixP T kk ww vv with hPC
  set PD := mixP T kk ww fun s => vv s ^ 2 with hPD
  set rA := mixR T kk (fun s => (ww s : ℝ)) fun _ => 1 with hrA
  set rC := mixR T kk (fun s => (ww s : ℝ)) fun s => (vv s : ℝ) with hrC
  set rD := mixR T kk (fun s => (ww s : ℝ)) fun s => (vv s : ℝ) ^ 2 with hrD
  have eA : ∀ t, (toR PA).eval t = rA t := by
    intro t; rw [hPA, mixP_eval, hrA]; simp
  have eC : ∀ t, (toR PC).eval t = rC t := by
    intro t; rw [hPC, mixP_eval]
  have eD : ∀ t, (toR PD).eval t = rD t := by
    intro t; rw [hPD, mixP_eval, hrD]; simp
  set LA : ℤ → ℝ := fun i => (cellLow PA MA D i : ℝ) / 10 ^ 9 with hLA
  set LC : ℤ → ℝ := fun i => (cellLow PC MC D i : ℝ) / 10 ^ 9 with hLC
  set LD : ℤ → ℝ := fun i => (cellLow PD MD D i : ℝ) / 10 ^ 9 with hLD
  -- the grid bound on the cells of `[−c_*, a]`
  have hcell : ∀ x : ℝ, -(87 / 100 : ℝ) ≤ x → x ≤ 318 / 625 →
      ∃ X : ℤ, pd ≤ X ∧ X < ad ∧ (X : ℝ) ≤ x * D ∧ x * D < (X : ℝ) + 1 ∧ LA X ≤ rA x ∧ LC X ≤ rC x
        ∧ LD X ≤ rD x := by
    intro x h1 h2
    obtain ⟨X, hX1, hX2, hX3, hX4⟩ := cell_x (pd := pd) (ad := ad) hD (x := x)
      (by rw [hpd]; exact h1)
      (lt_of_le_of_lt h2 had)
    have ha : (X : ℝ) / D ≤ x := by rw [div_le_iff₀ hDr]; exact hX3
    have hb : x ≤ ((X : ℝ) + 1) / D := by rw [le_div_iff₀ hDr]; exact hX4.le
    have g1 : -D ≤ X := by omega
    have g2 : X + 1 ≤ D := by omega
    refine ⟨X, hX1, hX2, hX3, hX4, ?_, ?_, ?_⟩
    · rw [← eA]; exact cellLow_le hA hD g1 g2 ha hb
    · rw [← eC]; exact cellLow_le hC hD g1 g2 ha hb
    · rw [← eD]; exact cellLow_le hDD hD g1 g2 ha hb
  -- the triangles: the cells of `p`, `x`, `y` that the enclosure of `y` allows
  set S : Finset (ℤ × ℤ × ℤ × ℤ × ℤ) :=
    ((Finset.Ico (-D) pd) ×ˢ (Finset.Ico pd ad) ×ˢ (Finset.Ico pd ad) ×ˢ (Finset.Ico pd ad)
      ×ˢ (Finset.Ico pd ad)).filter
      (fun t => Compat D t.1 t.2.1 t.2.2.1 ∧ Compat D t.1 t.2.2.2.1 t.2.2.2.2) with hS
  set val : ℤ × ℤ × ℤ × ℤ × ℤ → ℝ := fun t =>
    LA t.1 + ((m : ℝ) - 1) * (LA t.2.1 + LA t.2.2.1) +
        (n : ℝ) * (LC t.2.2.2.1 + LC t.2.2.2.2) with hval
  have hm' : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hn' : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hpt : ∀ p x1 y1 x2 y2 : ℝ, -1 ≤ p → p ≤ -(87 / 100 : ℝ) →
      -(87 / 100 : ℝ) ≤ x1 → x1 ≤ 318 / 625 → -(87 / 100 : ℝ) ≤ y1 → y1 ≤ 318 / 625 →
      -(87 / 100 : ℝ) ≤ x2 → x2 ≤ 318 / 625 → -(87 / 100 : ℝ) ≤ y2 → y2 ≤ 318 / 625 →
      (y1 - p * x1) ^ 2 ≤ (1 - p ^ 2) * (1 - x1 ^ 2) →
      (y2 - p * x2) ^ 2 ≤ (1 - p ^ 2) * (1 - x2 ^ 2) →
      ∃ t ∈ S, val t ≤ rA p + ((m : ℝ) - 1) * (rA x1 + rA y1) + (n : ℝ) * (rC x2 + rC y2) := by
    intro p x1 y1 x2 y2 hp1 hp2 hx1a hx1b hy1a hy1b hx2a hx2b hy2a hy2b hG1 hG2
    obtain ⟨pp, hpp1, hpp2, hpp3, hpp4⟩ := cell_p (pd := pd) hD hpd1 hp1 (by rw [hpd]; exact hp2)
    obtain ⟨X, hX1, hX2, hX3, hX4, hXA, -, -⟩ := hcell x1 hx1a hx1b
    obtain ⟨Y, hY1, hY2, hY3, hY4, hYA, -, -⟩ := hcell y1 hy1a hy1b
    obtain ⟨X', hX'1, hX'2, hX'3, hX'4, -, hX'C, -⟩ := hcell x2 hx2a hx2b
    obtain ⟨Y', hY'1, hY'2, hY'3, hY'4, -, hY'C, -⟩ := hcell y2 hy2a hy2b
    have hPD0 : -(D : ℝ) ≤ p * D := by nlinarith
    have sc : ∀ x y : ℝ, (y - p * x) ^ 2 ≤ (1 - p ^ 2) * (1 - x ^ 2) →
        (y * D * D - p * D * (x * D)) ^ 2 ≤
            ((D : ℝ) ^ 2 - (p * D) ^ 2) * ((D : ℝ) ^ 2 - (x * D) ^ 2) := by
      intro x y hG
      have e1 : (y * D * D - p * D * (x * D)) ^ 2 = (D : ℝ) ^ 4 * (y - p * x) ^ 2 := by ring
      have e2 : ((D : ℝ) ^ 2 - (p * D) ^ 2) * ((D : ℝ) ^ 2 - (x * D) ^ 2)
          = (D : ℝ) ^ 4 * ((1 - p ^ 2) * (1 - x ^ 2)) := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left hG (by positivity)
    have c1 : Compat D pp X Y := compat_sound hD (by omega) (by omega) (by omega) hPD0 hpp3 hpp4
      hX3 hX4.le hY3 hY4 (sc x1 y1 hG1)
    have c2 : Compat D pp X' Y' := compat_sound hD (by omega) (by omega) (by omega) hPD0 hpp3 hpp4
      hX'3 hX'4.le hY'3 hY'4 (sc x2 y2 hG2)
    have hppA : LA pp ≤ rA p := by
      rw [← eA]
      exact cellLow_le hA hD hpp1 (by omega) (by rw [div_le_iff₀ hDr]; exact hpp3)
        (by rw [le_div_iff₀ hDr]; exact hpp4)
    refine ⟨(pp, X, Y, X', Y'), ?_, ?_⟩
    · rw [hS, Finset.mem_filter]
      refine ⟨?_, c1, c2⟩
      simp only [Finset.mem_product, Finset.mem_Ico]
      exact ⟨⟨hpp1, hpp2⟩, ⟨hX1, hX2⟩, ⟨hY1, hY2⟩, ⟨hX'1, hX'2⟩, hY'1, hY'2⟩
    · show LA pp + ((m : ℝ) - 1) * (LA X + LA Y) + (n : ℝ) * (LC X' + LC Y') ≤ _
      exact add_le_add (add_le_add hppA (mul_le_mul_of_nonneg_left (add_le_add hXA hYA) hm'))
        (mul_le_mul_of_nonneg_left (add_le_add hX'C hY'C) hn')
  -- the set 𝖣: the least lower value over the cells of `[−c_*, a]`
  obtain ⟨Z0, hZ0, hZmin⟩ :=
      Finset.exists_min_image (Finset.Ico pd ad) LD ⟨pd, Finset.mem_Ico.mpr ⟨le_rfl, hpa⟩⟩
  have hd : ∀ x : ℝ, -(87 / 100 : ℝ) ≤ x → x ≤ 318 / 625 → LD Z0 ≤ rD x := by
    intro x h1 h2
    obtain ⟨X, hX1, hX2, -, -, -, -, hXD⟩ := hcell x h1 h2
    exact (hZmin X (Finset.mem_Ico.mpr ⟨hX1, hX2⟩)).trans hXD
  rw [Finset.mem_Ico] at hZ0
  by_cases hne : S.Nonempty
  · obtain ⟨t0, ht0, htmin⟩ := Finset.exists_min_image S val hne
    refine ⟨val t0, LD Z0, ?_, hd, ?_⟩
    · intro p x1 y1 x2 y2 hp1 hp2 hx1a hx1b hy1a hy1b hx2a hx2b hy2a hy2b hG1 hG2
      obtain ⟨t, ht, hle⟩ :=
          hpt p x1 y1 x2 y2 hp1 hp2 hx1a hx1b hy1a hy1b hx2a hx2b hy2a hy2b hG1 hG2
      exact (htmin t ht).trans hle
    · rw [hS, Finset.mem_filter] at ht0
      obtain ⟨hmem, c1, c2⟩ := ht0
      simp only [Finset.mem_product, Finset.mem_Ico] at hmem
      obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩, a9, a10⟩ := hmem
      have hq := hall t0.1 t0.2.1 t0.2.2.1 t0.2.2.2.1 t0.2.2.2.2 Z0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
        hZ0.1 hZ0.2 c1 c2
      have hr : ((B : ℚ) : ℝ) ≤ -(∑ s, (ww s : ℝ) * (2 * (m : ℝ) + (n : ℝ) * (vv s : ℝ) ^ 2))
          + ((m : ℝ) * ((cellLow PA MA D t0.1 : ℝ)
                + ((m : ℝ) - 1) * ((cellLow PA MA D t0.2.1 : ℝ) + (cellLow PA MA D t0.2.2.1 : ℝ))
                + (n : ℝ) * ((cellLow PC MC D t0.2.2.2.1 : ℝ) + (cellLow PC MC D t0.2.2.2.2 : ℝ)))
              + (n : ℝ) * ((n : ℝ) - 1) / 2 * (cellLow PD MD D Z0 : ℝ)) / 10 ^ 9 := by
        exact_mod_cast hq
      have e : -(∑ s, (ww s : ℝ) * (2 * (m : ℝ) + (n : ℝ) * (vv s : ℝ) ^ 2))
          + ((m : ℝ) * ((cellLow PA MA D t0.1 : ℝ)
                + ((m : ℝ) - 1) * ((cellLow PA MA D t0.2.1 : ℝ) + (cellLow PA MA D t0.2.2.1 : ℝ))
                + (n : ℝ) * ((cellLow PC MC D t0.2.2.2.1 : ℝ) + (cellLow PC MC D t0.2.2.2.2 : ℝ)))
              + (n : ℝ) * ((n : ℝ) - 1) / 2 * (cellLow PD MD D Z0 : ℝ)) / 10 ^ 9
          = -(∑ s, (ww s : ℝ) * (2 * (m : ℝ) + (n : ℝ) * (vv s : ℝ) ^ 2)) + (m : ℝ) * val t0
            + (n : ℝ) * ((n : ℝ) - 1) / 2 * LD Z0 := by
        simp only [hval, hLA, hLC, hLD]; ring
      rw [e] at hr
      exact hr
  · have hm0 : (0 : ℝ) < (m : ℝ) := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    refine ⟨(((B : ℚ) : ℝ) + (∑ s, (ww s : ℝ) * (2 * (m : ℝ) + (n : ℝ) * (vv s : ℝ) ^ 2))
        - (n : ℝ) * ((n : ℝ) - 1) / 2 * LD Z0) / (m : ℝ), LD Z0, ?_, hd, ?_⟩
    · intro p x1 y1 x2 y2 hp1 hp2 hx1a hx1b hy1a hy1b hx2a hx2b hy2a hy2b hG1 hG2
      obtain ⟨t, ht, -⟩ := hpt p x1 y1 x2 y2 hp1 hp2 hx1a hx1b hy1a hy1b hx2a hx2b hy2a hy2b hG1 hG2
      exact absurd ⟨t, ht⟩ hne
    · rw [mul_div_cancel₀ _ hm0.ne']
      linarith

end

end D4Packing.Bridge
