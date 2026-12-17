/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import D4Packing.StatementDefs

/-!
# Lemma 5.9: polar contraction

Points of a unit sphere are moved one at a time along great circles away from a center, which
stretches the angular distances (`key_ineq`, `ell_mv_mv`); iterating over the points gives Lemma 5.9
(`contraction` on the unit sphere of any real inner product space, `lem_contraction` as printed).
Lemma C.4 uses it on `S²`.
-/

namespace D4Packing.Radial
open Real

/-! ## One-variable facts -/

/-- `τ cos(τu) sin u − sin(τu) cos u ≥ 0` on `[0, π]` for `0 < τ ≤ 1`, so that `sin(τu)/sin u` is
nondecreasing. -/
theorem psi_nonneg {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ π) :
    0 ≤ τ * cos (τ * u) * sin u - sin (τ * u) * cos u := by
  set ψ : ℝ → ℝ := fun u => τ * cos (τ * u) * sin u - sin (τ * u) * cos u with hψ
  have hd : ∀ u, HasDerivAt ψ ((1 - τ ^ 2) * sin (τ * u) * sin u) u := by
    intro u
    have hl : HasDerivAt (fun u => τ * u) τ u := by simpa using (hasDerivAt_id u).const_mul τ
    have hc := (Real.hasDerivAt_cos (τ * u)).comp u hl
    have hs := (Real.hasDerivAt_sin (τ * u)).comp u hl
    refine (((hc.const_mul τ).mul (Real.hasDerivAt_sin u)).sub
      (hs.mul (Real.hasDerivAt_cos u))).congr_deriv ?_
    simp only [Function.comp]; ring
  have hmono : MonotoneOn ψ (Set.Icc 0 π) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 π)
    · exact (continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt).continuousOn
    · exact fun u _ => (hd u).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd x).deriv]
      have hsx : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le
      have hsτ : 0 ≤ sin (τ * x) := sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hx.1])
        (by nlinarith [hx.1, hx.2])
      have : 0 ≤ 1 - τ ^ 2 := by nlinarith
      positivity
  have := hmono ⟨le_refl 0, pi_pos.le⟩ ⟨hu0, hu1⟩ hu0
  simpa [hψ] using this

theorem phi_mono {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1) :
    MonotoneOn (fun u => sin (τ * u) / sin u) (Set.Ioo 0 π) := by
  have hsin : ∀ u ∈ Set.Ioo 0 π, sin u ≠ 0 := fun u hu => (sin_pos_of_pos_of_lt_pi hu.1 hu.2).ne'
  have hd : ∀ u ∈ Set.Ioo 0 π, HasDerivAt (fun u => sin (τ * u) / sin u)
      ((τ * cos (τ * u) * sin u - sin (τ * u) * cos u) / sin u ^ 2) u := by
    intro u hu
    have hl : HasDerivAt (fun u => τ * u) τ u := by simpa using (hasDerivAt_id u).const_mul τ
    have hs := (Real.hasDerivAt_sin (τ * u)).comp u hl
    refine (hs.div (Real.hasDerivAt_sin u) (hsin u hu)).congr_deriv ?_
    simp only [Function.comp]; ring
  apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 π)
  · exact fun u hu => (hd u hu).continuousAt.continuousWithinAt
  · rw [interior_Ioo]; exact fun u hu => (hd u hu).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hd x hx).deriv]
    exact div_nonneg (psi_nonneg h0 h1 hx.1.le hx.2.le) (sq_nonneg _)

theorem g_concave {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1) :
    ConcaveOn ℝ (Set.Icc (-1) 1) (fun x => cos (τ * arccos x)) := by
  have hd : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt (fun x => cos (τ * arccos x))
      (τ * (sin (τ * arccos x) / sin (arccos x))) x := by
    intro x hx
    have ha := Real.hasDerivAt_arccos (x := x) (by linarith [hx.1]) (by linarith [hx.2])
    have hl := ha.const_mul τ
    have hc := (Real.hasDerivAt_cos (τ * arccos x)).comp x hl
    refine hc.congr_deriv ?_
    rw [sin_arccos]; ring
  apply AntitoneOn.concaveOn_of_deriv (convex_Icc (-1) 1)
  · exact (Real.continuous_cos.comp (continuous_const.mul Real.continuous_arccos)).continuousOn
  · rw [interior_Icc]; exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx y hy hxy
    rw [(hd x hx).deriv, (hd y hy).deriv]
    have hmem : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, arccos t ∈ Set.Ioo 0 π := fun t ht =>
      ⟨Real.arccos_pos.mpr ht.2, Real.arccos_lt_pi.mpr ht.1⟩
    have := phi_mono h0 h1 (hmem y hy) (hmem x hx) (Real.arccos_le_arccos hxy)
    exact mul_le_mul_of_nonneg_left this h0.le

/-- The inequality behind the contraction: for `b, b' ∈ [0, π]`, `v ∈ [−1, 1]` and `0 < τ ≤ 1`, the
angle with cosine `cos τb cos τb' + sin τb sin τb' v` is at least `τ` times the angle with cosine
`cos b cos b' + sin b sin b' v`. -/
theorem key_ineq {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1) {b b' v : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ π)
    (hb0' : 0 ≤ b') (hb1' : b' ≤ π) (hv0 : -1 ≤ v) (hv1 : v ≤ 1) :
    τ * arccos (cos b * cos b' + sin b * sin b' * v)
      ≤ arccos (cos (τ * b) * cos (τ * b') + sin (τ * b) * sin (τ * b') * v) := by
  set g : ℝ → ℝ := fun x => cos (τ * arccos x) with hg
  have hconc := g_concave h0 h1
  set X := cos (b - b') with hX
  set X' := cos (b + b') with hX'
  have hold : cos b * cos b' + sin b * sin b' * v = (1 + v) / 2 * X + (1 - v) / 2 * X' := by
    rw [hX, hX', cos_sub, cos_add]; ring
  have hnew : cos (τ * b) * cos (τ * b') + sin (τ * b) * sin (τ * b') * v
      = (1 + v) / 2 * cos (τ * b - τ * b') + (1 - v) / 2 * cos (τ * b + τ * b') := by
    rw [cos_sub, cos_add]; ring
  have e1 : cos (τ * b - τ * b') = g X := by
    simp only [hg, hX]
    rw [← cos_abs (b - b'), arccos_cos (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith)]
    rw [← cos_abs (τ * b - τ * b'), show τ * b - τ * b' = τ * (b - b') by ring, abs_mul,
      abs_of_pos h0]
  have e2 : cos (τ * b + τ * b') ≤ g X' := by
    simp only [hg, hX']
    by_cases hs : b + b' ≤ π
    · rw [arccos_cos (by linarith) hs, mul_add]
    · push Not at hs
      have hc : cos (b + b') = cos (2 * π - (b + b')) := by
        rw [cos_sub, cos_two_pi, sin_two_pi]; ring
      rw [hc, arccos_cos (by linarith) (by linarith)]
      have hdiff := Real.cos_sub_cos (τ * b + τ * b') (τ * (2 * π - (b + b')))
      have hA : (τ * b + τ * b' + τ * (2 * π - (b + b'))) / 2 = τ * π := by ring
      have hB : (τ * b + τ * b' - τ * (2 * π - (b + b'))) / 2 = τ * (b + b' - π) := by ring
      rw [hA, hB] at hdiff
      have s1 : 0 ≤ sin (τ * π) :=
          sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
      have s2 : 0 ≤ sin (τ * (b + b' - π)) :=
        sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith [pi_pos])
      nlinarith [mul_nonneg s1 s2]
  have hXm : X ∈ Set.Icc (-1 : ℝ) 1 := ⟨neg_one_le_cos _, cos_le_one _⟩
  have hX'm : X' ∈ Set.Icc (-1 : ℝ) 1 := ⟨neg_one_le_cos _, cos_le_one _⟩
  have hcc := hconc.2 hXm hX'm (by linarith : (0 : ℝ) ≤ (1 + v) / 2)
      (by linarith : (0 : ℝ) ≤ (1 - v) / 2)
    (by ring)
  simp only [smul_eq_mul] at hcc
  have hle : cos (τ * b) * cos (τ * b') + sin (τ * b) * sin (τ * b') * v
      ≤ cos (τ * arccos (cos b * cos b' + sin b * sin b' * v)) := by
    rw [hnew, hold]
    have := mul_le_mul_of_nonneg_left e2 (by linarith : (0 : ℝ) ≤ (1 - v) / 2)
    rw [e1]
    calc (1 + v) / 2 * g X + (1 - v) / 2 * cos (τ * b + τ * b')
        ≤ (1 + v) / 2 * g X + (1 - v) / 2 * g X' := by linarith
      _ ≤ g ((1 + v) / 2 * X + (1 - v) / 2 * X') := hcc
  have hm0 : 0 ≤ τ * arccos (cos b * cos b' + sin b * sin b' * v) :=
    mul_nonneg h0.le (arccos_nonneg _)
  have hm1 : τ * arccos (cos b * cos b' + sin b * sin b' * v) ≤ π := by
    have := arccos_le_pi (cos b * cos b' + sin b * sin b' * v)
    nlinarith [arccos_nonneg (cos b * cos b' + sin b * sin b' * v)]
  calc τ * arccos (cos b * cos b' + sin b * sin b' * v)
      = arccos (cos (τ * arccos (cos b * cos b' + sin b * sin b' * v))) := (arccos_cos hm0 hm1).symm
    _ ≤ _ := arccos_le_arccos hle

/-! ## The move toward `−ĉ` on the unit sphere of a real inner product space -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The angular distance `ℓ(x, y) = arccos ⟨x, y⟩`. -/
noncomputable def ell (x y : E) : ℝ := arccos (inner ℝ x y)

theorem ell_comm (x y : E) : ell x y = ell y x := by unfold ell; rw [real_inner_comm]

/-- The angle `arccos(−⟨c, y⟩)` of `y` from `−c`. -/
noncomputable def bOf (c y : E) : ℝ := arccos (-(inner ℝ c y))

/-- The point `y` moved along the great circle from `−c` through `y`, its angle from `−c` multiplied
by `τ`. -/
noncomputable def mv (c : E) (τ : ℝ) (y : E) : E :=
  (-cos (τ * bOf c y)) • c + (sin (τ * bOf c y) * (sin (bOf c y))⁻¹) • (y - (inner ℝ c y) • c)

theorem inner_self_one {x : E} (hx : ‖x‖ = 1) : inner ℝ x x = (1 : ℝ) := by
  rw [real_inner_self_eq_norm_sq, hx, one_pow]

theorem inner_mem {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : -1 ≤ inner ℝ x y ∧ inner ℝ x y ≤ 1 := by
  have h := abs_real_inner_le_norm x y
  rw [hx, hy, mul_one] at h
  exact abs_le.mp h

theorem eq_of_inner_one {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : inner ℝ x y = (1 : ℝ)) :
    y = x := by
  have : ‖x - y‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hx, hy, h]; norm_num
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  exact (sub_eq_zero.mp (norm_eq_zero.mp this)).symm

section mvfacts
variable {c : E} (hc : ‖c‖ = 1) (τ : ℝ)
include hc

theorem cos_bOf {y : E} (hy : ‖y‖ = 1) : cos (bOf c y) = -(inner ℝ c y) := by
  have := inner_mem hc hy
  unfold bOf; rw [cos_arccos (by linarith) (by linarith)]

theorem sin_bOf_sq {y : E} (hy : ‖y‖ = 1) : sin (bOf c y) ^ 2 = 1 - inner ℝ c y ^ 2 := by
  have := inner_mem hc hy
  unfold bOf; rw [sin_arccos, sq_sqrt (by nlinarith)]; ring

omit hc in
theorem bOf_mem (y : E) : 0 ≤ bOf c y ∧ bOf c y ≤ π := ⟨arccos_nonneg _, arccos_le_pi _⟩

theorem inner_c_mv (y : E) : inner ℝ c (mv c τ y) = -cos (τ * bOf c y) := by
  have hcc := inner_self_one hc
  simp only [mv, inner_add_right, inner_smul_right, inner_sub_right, hcc]; ring

theorem inner_mv_mv (y y' : E) : inner ℝ (mv c τ y) (mv c τ y')
    = cos (τ * bOf c y) * cos (τ * bOf c y') + sin (τ * bOf c y) * sin (τ * bOf c y')
      * ((sin (bOf c y))⁻¹ * (sin (bOf c y'))⁻¹ * (inner ℝ y y' - inner ℝ c y * inner ℝ c y')) := by
  have hcc := inner_self_one hc
  simp only [mv, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, inner_sub_left,
    inner_sub_right, hcc, conj_trivial]
  rw [real_inner_comm y c, real_inner_comm y' c]
  ring

/-- The cosine of two points in terms of their angles from `−c` and a number `v ∈ [−1, 1]`; the same
`v` gives the cosine of the moved points. -/
theorem decomp {y y' : E} (hy : ‖y‖ = 1) (hy' : ‖y'‖ = 1) :
    ∃ v, -1 ≤ v ∧ v ≤ 1 ∧
      inner ℝ y y' = cos (bOf c y) * cos (bOf c y') + sin (bOf c y) * sin (bOf c y') * v ∧
      inner ℝ (mv c τ y) (mv c τ y') = cos (τ * bOf c y) * cos (τ * bOf c y')
        + sin (τ * bOf c y) * sin (τ * bOf c y') * v := by
  have hcc := inner_self_one hc
  set s := inner ℝ c y with hs
  set s' := inner ℝ c y' with hs'
  set P := y - s • c
  set P' := y' - s' • c
  have hPP : inner ℝ P P' = inner ℝ y y' - s * s' := by
    simp only [P, P', inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hcc,
      conj_trivial]
    try simp only [real_inner_comm c y]
    simp only [← hs, ← hs']; ring
  have hP : inner ℝ P P = 1 - s ^ 2 := by
    simp only [P, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hcc,
        conj_trivial,
      inner_self_one hy]
    rw [real_inner_comm c y, ← hs]; ring
  have hP' : inner ℝ P' P' = 1 - s' ^ 2 := by
    simp only [P', inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hcc,
        conj_trivial,
      inner_self_one hy']
    rw [real_inner_comm c y', ← hs']; ring
  have cs := real_inner_mul_inner_self_le P P'
  rw [hPP, hP, hP'] at cs
  have hsb := sin_bOf_sq hc hy
  have hsb' := sin_bOf_sq hc hy'
  have hcb := cos_bOf hc hy
  have hcb' := cos_bOf hc hy'
  have sb0 : 0 ≤ sin (bOf c y) := sin_nonneg_of_nonneg_of_le_pi (bOf_mem (c := c) y).1 (bOf_mem (c := c) y).2
  have sb0' : 0 ≤ sin (bOf c y') :=
      sin_nonneg_of_nonneg_of_le_pi (bOf_mem (c := c) y').1 (bOf_mem (c := c) y').2
  set D := inner ℝ y y' - s * s' with hD
  have hD2 : D ^ 2 ≤ (sin (bOf c y) * sin (bOf c y')) ^ 2 := by
    rw [mul_pow, hsb, hsb']; nlinarith
  refine ⟨(sin (bOf c y))⁻¹ * (sin (bOf c y'))⁻¹ * D, ?_, ?_, ?_, ?_⟩
  · by_cases h0 : sin (bOf c y) * sin (bOf c y') = 0
    · rw [← mul_inv, h0, inv_zero, zero_mul]; norm_num
    · have hpos : 0 < sin (bOf c y) * sin (bOf c y') :=
        lt_of_le_of_ne (mul_nonneg sb0 sb0') (Ne.symm h0)
      rw [← mul_inv, ← div_eq_inv_mul, le_div_iff₀ hpos]
      nlinarith [sq_nonneg (D + sin (bOf c y) * sin (bOf c y'))]
  · by_cases h0 : sin (bOf c y) * sin (bOf c y') = 0
    · rw [← mul_inv, h0, inv_zero, zero_mul]; norm_num
    · have hpos : 0 < sin (bOf c y) * sin (bOf c y') :=
        lt_of_le_of_ne (mul_nonneg sb0 sb0') (Ne.symm h0)
      rw [← mul_inv, ← div_eq_inv_mul, div_le_one hpos]
      nlinarith [sq_nonneg (D - sin (bOf c y) * sin (bOf c y'))]
  · rw [hcb, hcb']
    by_cases h0 : sin (bOf c y) * sin (bOf c y') = 0
    · have hD0 : D = 0 := by rw [h0] at hD2; nlinarith [sq_nonneg D]
      have : inner ℝ y y' = s * s' := by linarith [hD]
      rw [this, ← mul_inv]; simp [h0, hs, hs']
    · have : sin (bOf c y) * sin (bOf c y') * ((sin (bOf c y))⁻¹ * (sin (bOf c y'))⁻¹ * D) = D := by
        rw [← mul_inv, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
      rw [this, hD]; ring
  · rw [inner_mv_mv hc]

theorem norm_mv {y : E} (hy : ‖y‖ = 1) (hyc : y ≠ c) : ‖mv c τ y‖ = 1 := by
  have h := inner_mv_mv hc τ y y
  rw [inner_self_one hy] at h
  have hsb := sin_bOf_sq hc hy
  have hsq : inner ℝ (mv c τ y) (mv c τ y) = 1 := by
    rw [h]
    by_cases h0 : sin (bOf c y) = 0
    · have hs2 : inner ℝ c y ^ 2 = 1 := by rw [h0] at hsb; linarith
      have hs1 : inner ℝ c y ≠ 1 := fun h1 => hyc (eq_of_inner_one hc hy h1)
      have hsm : inner ℝ c y = -1 := by
        have : (inner ℝ c y - 1) * (inner ℝ c y + 1) = 0 := by ring_nf; linarith
        rcases mul_eq_zero.mp this with h | h
        · exact absurd (by linarith) hs1
        · linarith
      have hb : bOf c y = 0 := by unfold bOf; rw [hsm]; norm_num
      rw [hb]; simp
    · have e : (sin (bOf c y))⁻¹ * (sin (bOf c y))⁻¹ * (1 - inner ℝ c y * inner ℝ c y) = 1 := by
        have : 1 - inner ℝ c y * inner ℝ c y = sin (bOf c y) ^ 2 := by rw [hsb]; ring
        rw [this]; field_simp
      rw [e]; nlinarith [sin_sq_add_cos_sq (τ * bOf c y)]
  have : ‖mv c τ y‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hsq]
  have h0 := norm_nonneg (mv c τ y)
  nlinarith [sq_nonneg (‖mv c τ y‖ - 1)]

theorem ell_c_mv (h0 : 0 ≤ τ) (h1 : τ ≤ 1) {y : E} (_hy : ‖y‖ = 1) :
    ell c (mv c τ y) = τ * ell c y + (1 - τ) * π := by
  unfold ell
  rw [inner_c_mv hc, arccos_neg, arccos_cos (mul_nonneg h0 (bOf_mem (c := c) y).1)
    (by nlinarith [(bOf_mem (c := c) y).1, (bOf_mem (c := c) y).2, pi_pos])]
  have : arccos (inner ℝ c y) = π - bOf c y := by
    unfold bOf; rw [arccos_neg]; ring
  rw [this]; ring

theorem ell_mv_self (h0 : 0 ≤ τ) (h1 : τ ≤ 1) {y : E} (hy : ‖y‖ = 1) (hyc : y ≠ c) :
    ell y (mv c τ y) ≤ (1 - τ) * π := by
  have hcc := inner_self_one hc
  have hmv : inner ℝ y (mv c τ y) = cos ((1 - τ) * bOf c y) := by
    have e : inner ℝ y (mv c τ y) = cos (τ * bOf c y) * cos (bOf c y)
        + sin (τ * bOf c y) * (sin (bOf c y))⁻¹ * (1 - inner ℝ c y ^ 2) := by
      simp only [mv, inner_add_right, inner_smul_right, inner_sub_right, inner_self_one hy,
        cos_bOf hc hy]
      rw [real_inner_comm y c]; ring
    rw [e, ← sin_bOf_sq hc hy]
    by_cases hs0 : sin (bOf c y) = 0
    · have hs2 : inner ℝ c y ^ 2 = 1 := by have := sin_bOf_sq hc hy; rw [hs0] at this; linarith
      have hs1 : inner ℝ c y ≠ 1 := fun h1 => hyc (eq_of_inner_one hc hy h1)
      have hsm : inner ℝ c y = -1 := by
        have : (inner ℝ c y - 1) * (inner ℝ c y + 1) = 0 := by ring_nf; linarith
        rcases mul_eq_zero.mp this with h | h
        · exact absurd (by linarith) hs1
        · linarith
      have hb : bOf c y = 0 := by unfold bOf; rw [hsm]; norm_num
      rw [hb]; simp
    · have : sin (τ * bOf c y) * (sin (bOf c y))⁻¹ * sin (bOf c y) ^ 2
          = sin (τ * bOf c y) * sin (bOf c y) := by field_simp
      rw [this, show (1 - τ) * bOf c y = bOf c y - τ * bOf c y by ring, cos_sub]; ring
  unfold ell
  rw [hmv, arccos_cos (mul_nonneg (by linarith) (bOf_mem (c := c) y).1)
    (by nlinarith [(bOf_mem (c := c) y).1, (bOf_mem (c := c) y).2, pi_pos])]
  exact mul_le_mul_of_nonneg_left (bOf_mem (c := c) y).2 (by linarith)

theorem ell_mv_mv (h0 : 0 < τ) (h1 : τ ≤ 1) {y y' : E} (hy : ‖y‖ = 1) (hy' : ‖y'‖ = 1) :
    τ * ell y y' ≤ ell (mv c τ y) (mv c τ y') := by
  obtain ⟨v, hv0, hv1, hold, hnew⟩ := decomp hc τ hy hy'
  unfold ell
  rw [hold, hnew]
  exact key_ineq h0 h1 (bOf_mem (c := c) y).1 (bOf_mem (c := c) y).2 (bOf_mem (c := c) y').1 (bOf_mem (c := c) y').2 hv0 hv1

end mvfacts

/-! ## The iteration -/

theorem ell_eq_angle {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ell x y = InnerProductGeometry.angle x y := by
  unfold ell InnerProductGeometry.angle; rw [hx, hy]; simp

theorem ell_triangle {x y w : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hw : ‖w‖ = 1) :
    ell x w ≤ ell x y + ell y w := by
  rw [ell_eq_angle hx hw, ell_eq_angle hx hy, ell_eq_angle hy hw]
  exact InnerProductGeometry.angle_le_angle_add_angle x y w

theorem ell_self {x : E} (hx : ‖x‖ = 1) : ell x x = 0 := by
  unfold ell; rw [inner_self_one hx, arccos_one]

theorem ell_pos {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hne : x ≠ y) : 0 < ell x y := by
  unfold ell
  apply Real.arccos_pos.mpr
  rcases lt_or_eq_of_le (inner_mem hx hy).2 with h | h
  · exact h
  · exact absurd (eq_of_inner_one hx hy h).symm hne

section iter
variable {n : ℕ} (z : Fin n → ℝ)

/-- `z_a` if the point `a` is among the first `k` points, `0` otherwise. -/
def ze (k : ℕ) (a : Fin n) : ℝ := if a.val < k then z a else 0

/-- The sum `S_k` of the `z_a` over the first `k` points. -/
def Ssum (k : ℕ) : ℝ := ∑ a, ze z k a

/-- `ρ_k = 1/(1 + S_k/π)`. -/
noncomputable def rho (k : ℕ) : ℝ := 1 / (1 + Ssum z k / π)

theorem Ssum_succ {k : ℕ} (hk : k < n) : Ssum z (k + 1) = Ssum z k + z ⟨k, hk⟩ := by
  unfold Ssum
  have : ∀ a : Fin n, ze z (k + 1) a = ze z k a + (if a = ⟨k, hk⟩ then z a else 0) := by
    intro a
    unfold ze
    by_cases h1 : a.val < k
    · have : a ≠ ⟨k, hk⟩ := fun h => by rw [h] at h1; simp at h1
      rw [ite_eq_left (by omega), ite_eq_left h1, ite_eq_right this]; ring
    · by_cases h2 : a = ⟨k, hk⟩
      · subst h2; simp
      · have : a.val ≠ k := fun h => h2 (Fin.ext h)
        rw [ite_eq_right (by omega), ite_eq_right h1, ite_eq_right h2]; ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem Ssum_nonneg (hz : ∀ a, 0 ≤ z a) (k : ℕ) : 0 ≤ Ssum z k :=
  Finset.sum_nonneg fun a _ => by unfold ze; split_ifs <;> simp [hz a]

theorem rho_pos (hz : ∀ a, 0 ≤ z a) (k : ℕ) : 0 < rho z k := by
  unfold rho; have := Ssum_nonneg z hz k; positivity

theorem ze_nonneg (hz : ∀ a, 0 ≤ z a) (k : ℕ) (a : Fin n) : 0 ≤ ze z k a := by
  unfold ze; split_ifs <;> simp [hz a]

/-- The state after the first `k` points have been moved: the bounds of Lemma 5.9 with `S_k` in
place of `η`. -/
def Inv (y : Fin n → E) (k : ℕ) (Y : Fin n → E) : Prop :=
  (∀ a, ‖Y a‖ = 1) ∧
  (∀ a b, a ≠ b → rho z k * (ell (y a) (y b) + ze z k a + ze z k b) ≤ ell (Y a) (Y b)) ∧
  (∀ a, ell (y a) (Y a) ≤ Ssum z k)

theorem inv_all (y : Fin n → E) (hy : ∀ i, ‖y i‖ = 1) (hinj : Function.Injective y)
    (hz : ∀ a, 0 ≤ z a) :
    ∀ k ≤ n, ∃ Y, Inv z y k Y := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨y, hy, ?_, ?_⟩
    · intro a b _
      simp [rho, Ssum, ze]
    · intro a; rw [ell_self (hy a)]; exact Ssum_nonneg z hz 0
  | succ k ih =>
    intro hk
    have hkn : k < n := by omega
    obtain ⟨Y, hY1, hY2, hY3⟩ := ih (by omega)
    set K : Fin n := ⟨k, hkn⟩ with hK
    set c := Y K with hcdef
    have hc : ‖c‖ = 1 := hY1 K
    set τ := rho z (k + 1) / rho z k with hτ
    have hS : Ssum z (k + 1) = Ssum z k + z K := Ssum_succ z hkn
    have hS0 := Ssum_nonneg z hz k
    have hzk := hz K
    have hρk := rho_pos z hz k
    have hρk1 := rho_pos z hz (k + 1)
    have hτ0 : 0 < τ := div_pos hρk1 hρk
    have hτ1 : τ ≤ 1 := by
      rw [hτ, div_le_one hρk]; unfold rho; rw [hS]
      apply one_div_le_one_div_of_le (by positivity)
      have : 0 ≤ z K / π := div_nonneg hzk pi_pos.le
      rw [add_div]; linarith
    have hτρ : τ * rho z k = rho z (k + 1) := by rw [hτ]; field_simp
    have hmove : (1 - τ) * π = rho z (k + 1) * z K := by
      rw [hτ]; unfold rho; rw [hS]
      have hp := pi_pos
      have e1 : π + Ssum z k + z K ≠ 0 := by linarith
      have e2 : π + Ssum z k ≠ 0 := by linarith
      field_simp
      ring
    -- distinct from the center
    have hdist : ∀ a, a ≠ K → Y a ≠ c := by
      intro a ha heq
      have h := hY2 a K ha
      rw [heq, ell_self hc] at h
      have hpos := ell_pos (hy a) (hy K) (fun h' => ha (hinj h'))
      have := ze_nonneg z hz k a
      have := ze_nonneg z hz k K
      nlinarith
    set Y' : Fin n → E := fun a => if a = K then Y a else mv c τ (Y a) with hY'
    have hzeK : ze z k K = 0 := by unfold ze; simp [hK]
    have hzeK1 : ze z (k + 1) K = z K := by unfold ze; simp [hK]
    have hzeA : ∀ a, a ≠ K → ze z (k + 1) a = ze z k a := by
      intro a ha
      have : a.val ≠ k := fun h => ha (Fin.ext h)
      unfold ze
      by_cases h : a.val < k
      · rw [ite_eq_left (by omega), ite_eq_left h]
      · rw [ite_eq_right (by omega), ite_eq_right h]
    refine ⟨Y', ?_, ?_, ?_⟩
    · intro a
      simp only [hY']
      split_ifs with ha
      · exact hY1 a
      · exact norm_mv hc τ (hY1 a) (hdist a ha)
    · -- pairs
      have center : ∀ b, b ≠ K →
          rho z (k + 1) * (ell (y K) (y b) + ze z (k + 1) K + ze z (k + 1) b) ≤
              ell (Y' K) (Y' b) := by
        intro b hb
        simp only [hY', ite_eq_left rfl, ite_eq_right hb]
        rw [ell_c_mv hc τ hτ0.le hτ1 (hY1 b), hmove, hzeK1, hzeA b hb]
        have h := hY2 K b (Ne.symm hb)
        rw [hzeK] at h
        have := mul_le_mul_of_nonneg_left h hτ0.le
        rw [← mul_assoc, hτρ] at this
        nlinarith
      intro a b hab
      by_cases ha : a = K
      · subst ha; exact center b (Ne.symm hab)
      by_cases hb : b = K
      · subst hb
        have := center a ha
        rw [ell_comm (Y' K), ell_comm (y K)] at this
        linarith
      simp only [hY', ite_eq_right ha, ite_eq_right hb]
      rw [hzeA a ha, hzeA b hb]
      have h := hY2 a b hab
      have h2 := ell_mv_mv hc τ hτ0 hτ1 (hY1 a) (hY1 b)
      have := mul_le_mul_of_nonneg_left h hτ0.le
      rw [← mul_assoc, hτρ] at this
      linarith
    · intro a
      rw [hS]
      by_cases ha : a = K
      · simp only [hY', ite_eq_left ha]
        linarith [hY3 a]
      · simp only [hY', ite_eq_right ha]
        have ht := ell_triangle (hy a) (hY1 a) (norm_mv hc τ (hY1 a) (hdist a ha))
        have hm := ell_mv_self hc τ hτ0.le hτ1 (hY1 a) (hdist a ha)
        have hρ1 : rho z (k + 1) ≤ 1 := by
          unfold rho; rw [div_le_one (by have := Ssum_nonneg z hz (k + 1); positivity)]
          have := Ssum_nonneg z hz (k + 1); have : 0 ≤ Ssum z (k + 1) / π :=
              div_nonneg this pi_pos.le
          linarith
        have : rho z (k + 1) * z K ≤ z K := by nlinarith
        linarith [hY3 a]

end iter

/-- Lemma 5.9 on the unit sphere of any real inner product space. -/
theorem contraction (n : ℕ) (y : Fin n → E) (hy : ∀ i, ‖y i‖ = 1) (hinj : Function.Injective y)
    (z : Fin n → ℝ) (hz : ∀ i, 0 ≤ z i) :
    ∃ y' : Fin n → E, (∀ i, ‖y' i‖ = 1) ∧
      (∀ i j, i ≠ j → (ell (y i) (y j) + z i + z j) / (1 + (∑ l, z l) / π) ≤ ell (y' i) (y' j)) ∧
      ∀ i, ell (y i) (y' i) ≤ ∑ l, z l := by
  obtain ⟨Y, h1, h2, h3⟩ := inv_all z y hy hinj hz n le_rfl
  have hzen : ∀ a : Fin n, ze z n a = z a := fun a => by unfold ze; simp [a.isLt]
  have hSn : Ssum z n = ∑ l, z l := by unfold Ssum; simp only [hzen]
  refine ⟨Y, h1, ?_, ?_⟩
  · intro i j hij
    have := h2 i j hij
    rw [hzen, hzen, rho, hSn] at this
    rw [div_eq_mul_one_div, mul_comm]; exact this
  · intro i; rw [← hSn]; exact h3 i

/-- **Lemma 5.9.** Let `y₁, …, y_n` be distinct points of the unit sphere `S^{q−1}`, `q ≥ 3`, write
`ℓ(x, y) = arccos ⟨x, y⟩`, and let `η₁, …, η_n ≥ 0` with `η = Σ_i η_i`. Then there are points
`y'₁, …, y'_n` of `S^{q−1}` with `ℓ(y'_i, y'_j) ≥ (ℓ(y_i, y_j) + η_i + η_j)/(1 + η/π)` for `i ≠ j`
and `ℓ(y_i, y'_i) ≤ η`. (Here `q` is `d`, the `η_i` are `z i`, and the hypothesis `q ≥ 3` is not
used.) -/
theorem lem_contraction (d : ℕ) (_hd : 3 ≤ d) (n : ℕ) (y : Fin n → EuclideanSpace ℝ (Fin d))
    (hy : ∀ i, ‖y i‖ = 1) (hinj : Function.Injective y) (z : Fin n → ℝ) (hz : ∀ i, 0 ≤ z i) :
    ∃ y' : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, ‖y' i‖ = 1) ∧
      (∀ i j, i ≠ j → (ell (y i) (y j) + z i + z j) / (1 + (∑ l, z l) / π) ≤ ell (y' i) (y' j)) ∧
      ∀ i, ell (y i) (y' i) ≤ ∑ l, z l :=
  contraction n y hy hinj z hz

end D4Packing.Radial
