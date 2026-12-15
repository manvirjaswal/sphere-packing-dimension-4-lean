/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib
import D4Packing.Bridge.Defs

/-!
# The grid bound of Section D.6

The bound of Section D.6 ("Bounds on 𝓕") for a polynomial `g` with rational coefficients on a cell
`[i/D, (i + 1)/D]` of `[−1, 1]`, with `D = ω`: the minimum of `g` on the cell is at least its least
end value minus `max |g″|/(8ω²)`, with `max |g″|` bounded by the sum of the absolute values of the
Chebyshev coefficients of `g″`. The end values are rounded down to integer multiples of `10⁻⁹`.
-/

namespace D4Packing.Bridge
open Polynomial
noncomputable section

/-- A rational polynomial read as a real polynomial. -/
def toR (g : ℚ[X]) : ℝ[X] := g.map (algebraMap ℚ ℝ)

theorem toR_eval (g : ℚ[X]) (r : ℚ) : (toR g).eval (r : ℝ) = ((g.eval r : ℚ) : ℝ) := by
  have h := eval₂_at_apply (p := g) (algebraMap ℚ ℝ) r
  simpa [toR, eval_map, eq_ratCast] using h

/-- `ChebBound g M`: `g″ = Σ_k a_k T_k` with `T_k` the Chebyshev polynomials of the first kind and
`M = Σ_k |a_k|`, the bound of Section D.6 for `max |g″|` on `[−1, 1]`. -/
def ChebBound (g : ℚ[X]) (M : ℚ) : Prop :=
  ∃ (N : ℕ) (a : Fin N → ℚ),
    derivative (derivative g) = ∑ k : Fin N, C (a k) * Chebyshev.T ℚ (k.val : ℤ) ∧ ∑ k, |a k| = M

theorem ChebBound.nonneg {g : ℚ[X]} {M : ℚ} (h : ChebBound g M) : 0 ≤ M := by
  obtain ⟨N, a, _, hM⟩ := h
  rw [← hM]; exact Finset.sum_nonneg fun k _ => abs_nonneg (a k)

theorem ChebBound.abs_le {g : ℚ[X]} {M : ℚ} (h : ChebBound g M) {x : ℝ} (hx : |x| ≤ 1) :
    |(derivative (derivative (toR g))).eval x| ≤ (M : ℝ) := by
  obtain ⟨N, a, hg, hM⟩ := h
  have e : derivative (derivative (toR g))
      = ∑ k : Fin N, C ((a k : ℚ) : ℝ) * Chebyshev.T ℝ (k.val : ℤ) := by
    unfold toR
    rw [derivative_map, derivative_map, hg, Polynomial.map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.map_mul, map_C, Chebyshev.map_T, eq_ratCast]
  rw [e, eval_finsetSum, ← hM, Rat.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [eval_mul, eval_C, abs_mul, Rat.cast_abs]
  have h1 := Chebyshev.abs_eval_T_real_le_one (k.val : ℤ) hx
  nlinarith [abs_nonneg ((a k : ℚ) : ℝ), abs_nonneg ((Chebyshev.T ℝ (k.val : ℤ)).eval x)]

/-- The estimate behind the grid bound on one interval `[lo, hi]`, where `q − M t²/2` is
concave. -/
theorem interp_bound (q : ℝ[X]) (M lo hi x : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ t, lo ≤ t → t ≤ hi → (derivative (derivative q)).eval t ≤ M) (hx : lo ≤ x)
    (hx' : x ≤ hi) :
    min (q.eval lo) (q.eval hi) - M * (hi - lo) ^ 2 / 8 ≤ q.eval x := by
  set ψ : ℝ[X] := q - C (M / 2) * X ^ 2 with hψ
  have hd2 : ∀ t, (derivative (derivative ψ)).eval t = (derivative (derivative q)).eval t - M := by
    intro t
    simp [hψ]
    ring
  have hev : ∀ t, ψ.eval t = q.eval t - M / 2 * t ^ 2 := by
    intro t; simp [hψ]
  have e1 : deriv (fun t => ψ.eval t) = fun t => (derivative ψ).eval t := funext fun t => ψ.deriv
  have hconc : ConcaveOn ℝ (Set.Icc lo hi) (fun t => ψ.eval t) := by
    apply concaveOn_of_deriv2_nonpos' (convex_Icc lo hi)
    · exact ψ.differentiable.differentiableOn
    · rw [e1]; exact (derivative ψ).differentiable.differentiableOn
    · intro t ht
      show deriv (deriv fun t => ψ.eval t) t ≤ 0
      rw [e1, Polynomial.deriv, hd2]
      linarith [hM t ht.1 ht.2]
  rcases eq_or_lt_of_le (hx.trans hx') with hEq | hlt
  · have hxl : x = lo := le_antisymm (hEq ▸ hx') hx
    rw [hxl, ← hEq]
    have : min (q.eval lo) (q.eval lo) = q.eval lo := min_self _
    rw [this]; nlinarith
  · have hd : 0 < hi - lo := sub_pos.mpr hlt
    set a : ℝ := (hi - x) / (hi - lo) with ha
    set b : ℝ := (x - lo) / (hi - lo) with hb
    have ha0 : 0 ≤ a := div_nonneg (sub_nonneg.mpr hx') hd.le
    have hb0 : 0 ≤ b := div_nonneg (sub_nonneg.mpr hx) hd.le
    have hab : a + b = 1 := by rw [ha, hb]; field_simp; ring
    have hxe : a * lo + b * hi = x := by rw [ha, hb]; field_simp; ring
    have hc := hconc.2 (Set.left_mem_Icc.mpr hlt.le) (Set.right_mem_Icc.mpr hlt.le) ha0 hb0 hab
    simp only [smul_eq_mul] at hc
    rw [hxe, hev, hev, hev] at hc
    have hsq : a * lo ^ 2 + b * hi ^ 2 - x ^ 2 = (x - lo) * (hi - x) := by
      rw [ha, hb]; field_simp; ring
    have h4 : (x - lo) * (hi - x) ≤ (hi - lo) ^ 2 / 4 := by nlinarith [sq_nonneg (hi + lo - 2 * x)]
    have hmin : min (q.eval lo) (q.eval hi) ≤ a * q.eval lo + b * q.eval hi := by
      have h1 := min_le_left (q.eval lo) (q.eval hi)
      have h2 := min_le_right (q.eval lo) (q.eval hi)
      calc min (q.eval lo) (q.eval hi)
          = a * min (q.eval lo) (q.eval hi) + b * min (q.eval lo) (q.eval hi) := by
            rw [← add_mul, hab, one_mul]
        _ ≤ a * q.eval lo + b * q.eval hi :=
            add_le_add (mul_le_mul_of_nonneg_left h1 ha0) (mul_le_mul_of_nonneg_left h2 hb0)
    have h8 : M / 2 * (a * lo ^ 2 + b * hi ^ 2 - x ^ 2) ≤ M * (hi - lo) ^ 2 / 8 := by
      rw [hsq]
      have := mul_le_mul_of_nonneg_left h4 (by linarith : (0 : ℝ) ≤ M / 2)
      linarith
    linarith

/-- The end value at the grid point `i/D`, rounded down: `⌊(g(i/D) − M/(8D²)) · 10⁹⌋`. -/
def cellVal (g : ℚ[X]) (M : ℚ) (D i : ℤ) : ℤ :=
    ⌊(g.eval ((i : ℚ) / D) - M / (8 * (D : ℚ) ^ 2)) * 10 ^ 9⌋

/-- The lower value on the cell `[i/D, (i + 1)/D]`: the smaller of its two end values. -/
def cellLow (g : ℚ[X]) (M : ℚ) (D i : ℤ) : ℤ := min (cellVal g M D i) (cellVal g M D (i + 1))

theorem cellVal_le (g : ℚ[X]) (M : ℚ) (D j : ℤ) :
    (cellVal g M D j : ℝ) / 10 ^ 9 ≤ (toR g).eval ((j : ℝ) / D) - (M : ℝ) / (8 * (D : ℝ) ^ 2) := by
  have hf : ((cellVal g M D j : ℤ) : ℚ) ≤ (g.eval ((j : ℚ) / D) - M / (8 * (D : ℚ) ^ 2)) * 10 ^ 9 :=
    Int.floor_le _
  have hf' : ((cellVal g M D j : ℤ) : ℝ)
      ≤ (((g.eval ((j : ℚ) / D) : ℚ) : ℝ) - (M : ℝ) / (8 * (D : ℝ) ^ 2)) *
          10 ^ 9 := by exact_mod_cast hf
  have e := toR_eval g ((j : ℚ) / D)
  push_cast at e
  rw [← e] at hf'
  rw [div_le_iff₀ (by norm_num)]
  exact hf'

/-- The grid bound of Section D.6: on a cell `[i/D, (i + 1)/D] ⊂ [−1, 1]`, `g ≥ cellLow/10⁹`. -/
theorem cellLow_le {g : ℚ[X]} {M : ℚ} (hg : ChebBound g M) {D i : ℤ} (hD : 0 < D) (h1 : -D ≤ i)
    (h2 : i + 1 ≤ D) {x : ℝ} (hx : (i : ℝ) / D ≤ x) (hx' : x ≤ ((i : ℝ) + 1) / D) :
    (cellLow g M D i : ℝ) / 10 ^ 9 ≤ (toR g).eval x := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hM0 : (0 : ℝ) ≤ M := by exact_mod_cast hg.nonneg
  have hlo : (-1 : ℝ) ≤ (i : ℝ) / D := by
    rw [le_div_iff₀ hDr]
    have : ((-D : ℤ) : ℝ) ≤ i := by exact_mod_cast h1
    push_cast at this; linarith
  have hhi : ((i : ℝ) + 1) / D ≤ 1 := by
    rw [div_le_iff₀ hDr]
    have : ((i + 1 : ℤ) : ℝ) ≤ D := by exact_mod_cast h2
    push_cast at this; linarith
  have hb := interp_bound (toR g) (M : ℝ) ((i : ℝ) / D) (((i : ℝ) + 1) / D) x hM0
    (fun t ht1 ht2 => le_of_abs_le (hg.abs_le (abs_le.mpr ⟨by linarith, by linarith⟩))) hx hx'
  have hw : ((i : ℝ) + 1) / D - (i : ℝ) / D = 1 / D := by field_simp; ring
  rw [hw] at hb
  have hv1 := cellVal_le g M D i
  have hv2 := cellVal_le g M D (i + 1)
  push_cast at hv2
  have h3 : (cellLow g M D i : ℝ) ≤ (cellVal g M D i : ℝ) := by
    unfold cellLow; exact_mod_cast min_le_left _ _
  have h4 : (cellLow g M D i : ℝ) ≤ (cellVal g M D (i + 1) : ℝ) := by
    unfold cellLow; exact_mod_cast min_le_right _ _
  have h5 : (cellLow g M D i : ℝ) / 10 ^ 9
      ≤ min ((toR g).eval ((i : ℝ) / D))
          ((toR g).eval (((i : ℝ) + 1) / D)) - (M : ℝ) / (8 * (D : ℝ) ^ 2) := by
    have e3 : (cellLow g M D i : ℝ) / 10 ^ 9 ≤ (cellVal g M D i : ℝ) / 10 ^ 9 :=
      div_le_div_of_nonneg_right h3 (by norm_num)
    have e4 : (cellLow g M D i : ℝ) / 10 ^ 9 ≤ (cellVal g M D (i + 1) : ℝ) / 10 ^ 9 :=
      div_le_div_of_nonneg_right h4 (by norm_num)
    have : (cellLow g M D i : ℝ) / 10 ^ 9 + (M : ℝ) / (8 * (D : ℝ) ^ 2)
        ≤ min ((toR g).eval ((i : ℝ) / D)) ((toR g).eval (((i : ℝ) + 1) / D)) :=
      le_min (by linarith) (by linarith)
    linarith
  have h6 : (M : ℝ) * (1 / (D : ℝ)) ^ 2 / 8 = (M : ℝ) / (8 * (D : ℝ) ^ 2) := by field_simp
  rw [h6] at hb
  linarith

end

end D4Packing.Bridge
