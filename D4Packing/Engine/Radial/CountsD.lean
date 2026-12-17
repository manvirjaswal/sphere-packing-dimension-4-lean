/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Engine.Radial.Counts

/-!
# Lemma C.5 (b): a count with slopes

The slope `μ = −∂Π/∂η` of the projected cosine, its monotonicity and its two bounds, the moves of
the heights `η_i, η_j` to `q'`, and Lemma C.5 (b) (`lem_counts_d`). The number `q̲ = q' − v'/L₋` of
the paper is `hs` here, and the Tammes values (`TammesValues`) are a hypothesis.
-/

namespace D4Packing.Radial
open Real Finset D4Packing.PackingBounds

/-! ## The slope `μ = −∂Π/∂η` -/

/-- The slope `μ(x̄; η, η') = (η' − x̄η)/((1 − η²)^{3/2} (1 − η'²)^{1/2})`, written with one square
root. -/
noncomputable def mu (x η η' : ℝ) : ℝ :=
    (η' - x * η) / ((1 - η ^ 2) * sqrt ((1 - η ^ 2) * (1 - η' ^ 2)))

theorem deriv_val (x η η' s : ℝ) (hs : 0 < s) (hs2 : s ^ 2 = (1 - η ^ 2) * (1 - η' ^ 2))
    (hη : η ^ 2 < 1) :
    (-η' * s - (x - η * η') * ((-(2 * η) * (1 - η' ^ 2)) / (2 * s))) / s ^ 2 =
      -((η' - x * η) / ((1 - η ^ 2) * s)) := by
  have e1 : (-(2 * η) * (1 - η' ^ 2)) / (2 * s) * s = -(η * (1 - η' ^ 2)) := by
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]; ring
  have hNs : (-η' * s - (x - η * η') * ((-(2 * η) * (1 - η' ^ 2)) / (2 * s))) * s =
      (1 - η' ^ 2) * (x * η - η') := by
    have : (-η' * s - (x - η * η') * ((-(2 * η) * (1 - η' ^ 2)) / (2 * s))) * s =
        -η' * s ^ 2 - (x - η * η') * ((-(2 * η) * (1 - η' ^ 2)) / (2 * s) * s) := by ring
    rw [this, e1, hs2]; ring
  have h1 : 0 < 1 - η ^ 2 := by linarith
  rw [neg_div', div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (1 - η ^ 2) * hNs + (η' - x * η) * hs2

/-- `∂Π/∂η = −μ`. -/
theorem hasDerivAt_PiF_val (x η' : ℝ) {η : ℝ} (hη : η ^ 2 < 1) (hη' : η' ^ 2 < 1) :
    HasDerivAt (fun e => PiF x e η') (-(mu x η η')) η := by
  have hgpos : 0 < (1 - η ^ 2) * (1 - η' ^ 2) := by apply mul_pos <;> linarith
  have hgd : HasDerivAt (fun e => (1 - e ^ 2) * (1 - η' ^ 2)) (-(2 * η) * (1 - η' ^ 2)) η := by
    have h := ((hasDerivAt_pow 2 η).const_sub 1).mul_const (1 - η' ^ 2)
    convert h using 1; push_cast; ring
  have hsd := hgd.sqrt hgpos.ne'
  have hnd : HasDerivAt (fun e => x - e * η') (-η') η := (hasDerivAt_mul_const η').const_sub x
  have hs0 : sqrt ((1 - η ^ 2) * (1 - η' ^ 2)) ≠ 0 := (Real.sqrt_pos.mpr hgpos).ne'
  have hq := hnd.div hsd hs0
  exact hq.congr_deriv (deriv_val x η η' _ (Real.sqrt_pos.mpr hgpos) (Real.sq_sqrt hgpos.le) hη)

theorem PiF_mvt {x η' a b : ℝ} (hη' : η' ^ 2 < 1) (ha : -1 < a) (hab : a < b) (hb : b < 1) :
    ∃ ξ ∈ Set.Ioo a b, PiF x b η' - PiF x a η' = -(mu x ξ η') * (b - a) := by
  obtain ⟨ξ, hξ, hd⟩ := exists_hasDerivAt_eq_slope (fun e => PiF x e η') (fun e => -(mu x e η')) hab
    ((PiF_cont hη').mono (fun e he => ⟨by linarith [he.1], by linarith [he.2]⟩))
    (fun e he => hasDerivAt_PiF_val x η' (by nlinarith [he.1, he.2]) hη')
  refine ⟨ξ, hξ, ?_⟩
  rw [hd, div_mul_cancel₀ _ (by linarith)]

/-! ## Monotonicity of `μ` -/

theorem mu_diag {x a : ℝ} (ha : a ^ 2 < 1) :
    mu x a a = a * (1 - x) / ((1 - a ^ 2) * (1 - a ^ 2)) := by
  unfold mu
  rw [Real.sqrt_mul_self (by linarith)]; ring

theorem mu_nonneg {x e η' : ℝ} (he : e ^ 2 < 1) (_hη' : η' ^ 2 < 1) (h : x * e ≤ η') :
    0 ≤ mu x e η' := by
  unfold mu
  exact div_nonneg (by linarith) (mul_nonneg (by linarith) (Real.sqrt_nonneg _))

/-- `μ` increases in `η'` where its numerator is nonnegative. -/
theorem mu_mono_right {x e a b : ℝ} (he : e ^ 2 < 1) (ha0 : 0 ≤ a) (hab : a ≤ b) (hb : b < 1)
    (hnum : x * e ≤ a) : mu x e a ≤ mu x e b := by
  unfold mu
  have h1 : 0 < 1 - e ^ 2 := by linarith
  have hb2 : 0 < 1 - b ^ 2 := by nlinarith
  have hd : 0 < (1 - e ^ 2) * sqrt ((1 - e ^ 2) * (1 - b ^ 2)) :=
    mul_pos h1 (Real.sqrt_pos.mpr (mul_pos h1 hb2))
  have hdle : (1 - e ^ 2) * sqrt ((1 - e ^ 2) * (1 - b ^ 2)) ≤
      (1 - e ^ 2) * sqrt ((1 - e ^ 2) * (1 - a ^ 2)) := by
    apply mul_le_mul_of_nonneg_left _ h1.le
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ h1.le
    nlinarith
  calc (a - x * e) / ((1 - e ^ 2) * sqrt ((1 - e ^ 2) * (1 - a ^ 2)))
      ≤ (a - x * e) / ((1 - e ^ 2) * sqrt ((1 - e ^ 2) * (1 - b ^ 2))) :=
        div_le_div_of_nonneg_left (by linarith) hd hdle
    _ ≤ (b - x * e) / ((1 - e ^ 2) * sqrt ((1 - e ^ 2) * (1 - b ^ 2))) :=
        div_le_div_of_nonneg_right (by linarith) hd.le

/-- `ψ(η) = (η' − x̄η)²/(1 − η²)³`, so that `μ² = ψ/(1 − η'²)`. -/
noncomputable def psiF (x η' e : ℝ) : ℝ := (η' - x * e) ^ 2 / (1 - e ^ 2) ^ 3

theorem mu_sq {x e η' : ℝ} (he : e ^ 2 < 1) (hη' : η' ^ 2 < 1) :
    mu x e η' ^ 2 = psiF x η' e / (1 - η' ^ 2) := by
  unfold mu psiF
  have h1 : 0 < 1 - e ^ 2 := by linarith
  have h2 : 0 < 1 - η' ^ 2 := by linarith
  rw [div_pow, mul_pow, Real.sq_sqrt (mul_pos h1 h2).le]
  field_simp

theorem psi_num_nonneg (x η' e : ℝ) (h1 : 0 ≤ η' - x * e)
    (h2 : 0 ≤ 3 * e * η' - x * (1 + 2 * e ^ 2)) :
    0 ≤ ((-(2 * x * (η' - x * e))) * (1 - e ^ 2) ^ 3 - (η' - x * e) ^ 2 *
        (-(6 * e * (1 - e ^ 2) ^ 2))) /
      ((1 - e ^ 2) ^ 3) ^ 2 := by
  apply div_nonneg _ (sq_nonneg _)
  have : (-(2 * x * (η' - x * e))) * (1 - e ^ 2) ^ 3 - (η' - x * e) ^ 2 *
      (-(6 * e * (1 - e ^ 2) ^ 2)) =
      2 * ((1 - e ^ 2) ^ 2) * ((η' - x * e) * (3 * e * η' - x * (1 + 2 * e ^ 2))) := by ring
  rw [this]
  exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg h1 h2)

theorem hasDerivAt_psi (x η' : ℝ) {e : ℝ} (he : e ^ 2 < 1) :
    ∃ D, HasDerivAt (psiF x η') D e ∧
      (0 ≤ η' - x * e → 0 ≤ 3 * e * η' - x * (1 + 2 * e ^ 2) → 0 ≤ D) := by
  have hf : HasDerivAt (fun e => (η' - x * e) ^ 2) (-(2 * x * (η' - x * e))) e := by
    have h := (((hasDerivAt_id' e).const_mul x).const_sub η').pow 2
    convert h using 1; push_cast; ring
  have hg : HasDerivAt (fun e => (1 - e ^ 2) ^ 3) (-(6 * e * (1 - e ^ 2) ^ 2)) e := by
    have h := ((hasDerivAt_pow 2 e).const_sub 1).pow 3
    convert h using 1; push_cast; ring
  have hg0 : (1 - e ^ 2) ^ 3 ≠ 0 := pow_ne_zero 3 (by linarith)
  exact ⟨_, hf.div hg hg0, fun h1 h2 => psi_num_nonneg x η' e h1 h2⟩

/-- The sign condition `3ηη' − x̄(1 + 2η²) ≥ 0` for `η ∈ [q̲, 1)`, `η' ≥ q̲` and `0 ≤ x̄ ≤ C₀`, when
`3q̲² > C₀(1 + 2q̲²)` and `q̲ > C₀ > 0` (by concavity in `η`; `q̲` is `h` here). -/
theorem sign_cond {x C0 h e η' : ℝ} (hx0 : 0 ≤ x) (hxC : x ≤ C0) (hC0 : 0 < C0) (hCh : C0 < h)
    (h3 : C0 * (1 + 2 * h ^ 2) < 3 * h ^ 2) (he1 : h ≤ e) (he2 : e < 1) (hη' : h ≤ η') :
    0 ≤ 3 * e * η' - x * (1 + 2 * e ^ 2) := by
  have hh1 : h < 1 := by linarith
  have key : (3 * e * h - C0 * (1 + 2 * e ^ 2)) * (1 - h) =
      (1 - e) * (3 * h ^ 2 - C0 * (1 + 2 * h ^ 2)) + (e - h) * (3 * h - 3 * C0) +
        2 * C0 * (e - h) * (1 - e) * (1 - h) := by ring
  have p1 : 0 ≤ (1 - e) * (3 * h ^ 2 - C0 * (1 + 2 * h ^ 2)) :=
      mul_nonneg (by linarith) (by linarith)
  have p2 : 0 ≤ (e - h) * (3 * h - 3 * C0) := mul_nonneg (by linarith) (by linarith)
  have p3 : 0 ≤ 2 * C0 * (e - h) * (1 - e) * (1 - h) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)
  have hp : 0 ≤ 3 * e * h - C0 * (1 + 2 * e ^ 2) := by
    by_contra hc; push Not at hc
    have : (3 * e * h - C0 * (1 + 2 * e ^ 2)) * (1 - h) < 0 :=
        mul_neg_of_neg_of_pos hc (by linarith)
    linarith
  have hh0 : 0 < h := by linarith
  have q1 : 3 * e * h ≤ 3 * e * η' := by nlinarith
  have q2 : x * (1 + 2 * e ^ 2) ≤ C0 * (1 + 2 * e ^ 2) := by nlinarith [sq_nonneg e]
  linarith

theorem psi_mono {x C0 h η' : ℝ} (hx0 : 0 ≤ x) (hxC : x ≤ C0) (hC0 : 0 < C0) (hCh : C0 < h)
    (h3 : C0 * (1 + 2 * h ^ 2) < 3 * h ^ 2) (hη' : h ≤ η') :
    MonotoneOn (psiF x η') (Set.Ico h 1) := by
  have hh0 : 0 < h := by linarith
  have sq1 : ∀ e ∈ Set.Ico h 1, e ^ 2 < 1 := fun e he => by nlinarith [he.1, he.2]
  apply monotoneOn_of_deriv_nonneg (convex_Ico h 1)
  · intro e he
    obtain ⟨D, hD, -⟩ := hasDerivAt_psi x η' (sq1 e he)
    exact hD.continuousAt.continuousWithinAt
  · rw [interior_Ico]
    intro e he
    obtain ⟨D, hD, -⟩ := hasDerivAt_psi x η' (sq1 e ⟨he.1.le, he.2⟩)
    exact hD.differentiableAt.differentiableWithinAt
  · rw [interior_Ico]
    intro e he
    obtain ⟨D, hD, hDn⟩ := hasDerivAt_psi x η' (sq1 e ⟨he.1.le, he.2⟩)
    rw [hD.deriv]
    apply hDn
    · nlinarith [he.1, he.2]
    · exact sign_cond hx0 hxC hC0 hCh h3 he.1.le he.2 hη'

/-- `μ` increases in `η` on `[q̲, 1)` for `η' ∈ [q̲, 1)` (`q̲` is `h` here). -/
theorem mu_mono_left {x C0 h a b η' : ℝ} (hx0 : 0 ≤ x) (hxC : x ≤ C0) (hC0 : 0 < C0) (hCh : C0 < h)
    (h3 : C0 * (1 + 2 * h ^ 2) < 3 * h ^ 2) (hη' : h ≤ η') (hη'1 : η' < 1)
    (ha : h ≤ a) (hab : a ≤ b) (hb : b < 1) : mu x a η' ≤ mu x b η' := by
  have hh0 : 0 < h := by linarith
  have ha2 : a ^ 2 < 1 := by nlinarith
  have hb2 : b ^ 2 < 1 := by nlinarith
  have hη'2 : η' ^ 2 < 1 := by nlinarith
  have hpsi := psi_mono hx0 hxC hC0 hCh h3 hη' ⟨ha, by linarith⟩ ⟨by linarith, hb⟩ hab
  have s1 := mu_sq (x := x) ha2 hη'2
  have s2 := mu_sq (x := x) hb2 hη'2
  have hle : mu x a η' ^ 2 ≤ mu x b η' ^ 2 := by
    rw [s1, s2]; exact div_le_div_of_nonneg_right hpsi (by linarith)
  have n1 : 0 ≤ mu x a η' := mu_nonneg ha2 hη'2 (by nlinarith)
  have n2 : 0 ≤ mu x b η' := mu_nonneg hb2 hη'2 (by nlinarith)
  by_contra hc; push Not at hc
  nlinarith

/-! ## The two bounds on `μ` -/

section bounds
variable {x C0 h q Lm Lp α0 : ℝ}

/-- On `[q̲, 1)²`, `μ ≥ μ(q̲, q̲) ≥ q̲(1 − C₀)/(1 − q̲²)² ≥ L₊α₀/(1 − q'²)` (`q̲` is `h` here). -/
theorem mu_lower (hx0 : 0 ≤ x) (hxC : x ≤ C0) (hC0 : 0 < C0) (hCh : C0 < h) (hq1 : q < 1)
    (h3 : C0 * (1 + 2 * h ^ 2) < 3 * h ^ 2) (_hC1 : C0 < 1)
    (h5 : Lp * α0 * (1 - h ^ 2) ^ 2 ≤ h * (1 - C0) * (1 - q ^ 2)) {e η' : ℝ}
    (he : h ≤ e) (he1 : e < 1) (hη' : h ≤ η') (hη'1 : η' < 1) (hq0 : 0 < q) :
    Lp * α0 / (1 - q ^ 2) ≤ mu x e η' := by
  have hh0 : 0 < h := by linarith
  have hh1 : h < 1 := by linarith
  have hh2 : h ^ 2 < 1 := by nlinarith
  have hq2 : 0 < 1 - q ^ 2 := by nlinarith
  have m1 := mu_mono_left hx0 hxC hC0 hCh h3 hη' hη'1 (le_refl h) he he1
  have m2 := mu_mono_right (x := x) (e := h) hh2 hh0.le hη' hη'1 (by nlinarith)
  rw [mu_diag hh2] at m2
  have hd : 0 < (1 - h ^ 2) * (1 - h ^ 2) := mul_pos (by linarith) (by linarith)
  have m3 : h * (1 - C0) / ((1 - h ^ 2) * (1 - h ^ 2)) ≤
      h * (1 - x) / ((1 - h ^ 2) * (1 - h ^ 2)) :=
    div_le_div_of_nonneg_right (by nlinarith) hd.le
  have m4 : Lp * α0 / (1 - q ^ 2) ≤ h * (1 - C0) / ((1 - h ^ 2) * (1 - h ^ 2)) := by
    rw [div_le_div_iff₀ hq2 hd]; nlinarith [h5]
  linarith

/-- On `[q̲, q']²`, `μ ≤ μ(q', q') = q'(1 − x̄)/(1 − q'²)² ≤ q'/(2(1 − q'²)²) ≤ L₋α₀/(1 − q'²)`, for
`x̄ ≥ ½` (`q̲` is `h` here). -/
theorem mu_upper (hx0 : 1 / 2 ≤ x) (hxC : x ≤ C0) (hC0 : 0 < C0) (hCh : C0 < h) (hhq : h ≤ q)
    (hq1 : q < 1)
    (h3 : C0 * (1 + 2 * h ^ 2) < 3 * h ^ 2) (h4 : q ≤ 2 * Lm * α0 * (1 - q ^ 2)) {e η' : ℝ}
    (he : h ≤ e) (he1 : e ≤ q) (hη' : h ≤ η') (hη'1 : η' ≤ q) :
    mu x e η' ≤ Lm * α0 / (1 - q ^ 2) := by
  have hh0 : 0 < h := by linarith
  have hq0 : 0 < q := by linarith
  have hq2' : q ^ 2 < 1 := by nlinarith
  have hq2 : 0 < 1 - q ^ 2 := by linarith
  have he2 : e ^ 2 < 1 := by nlinarith
  have m1 := mu_mono_right (x := x) he2 (by linarith) hη'1 hq1 (by nlinarith)
  have m2 := mu_mono_left (by linarith) hxC hC0 hCh h3 hhq hq1 he he1 hq1 (x := x)
  rw [mu_diag hq2'] at m2
  have hd : 0 < (1 - q ^ 2) * (1 - q ^ 2) := by positivity
  have m3 : q * (1 - x) / ((1 - q ^ 2) * (1 - q ^ 2)) ≤ Lm * α0 / (1 - q ^ 2) := by
    rw [div_le_div_iff₀ hd hq2]
    have e1 : q * (1 - x) * (1 - q ^ 2) ≤ q / 2 * (1 - q ^ 2) := by
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ x - 1 / 2) (mul_pos hq0 hq2).le]
    have e2 : q / 2 * (1 - q ^ 2) ≤ Lm * α0 * (1 - q ^ 2) * (1 - q ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_right h4 hq2.le]
    nlinarith
  linarith

end bounds

/-! ## Moving the heights to `q'` -/

section moves
variable {x C0 h q Lm Lp α0 : ℝ}

/-- The hypotheses of Lemma C.5 (b) on the constants, with `x̄ ∈ [½, C₀]` (`q̲` is `h` here). -/
structure DHyp (x C0 h q Lm Lp α0 : ℝ) : Prop where
  /-- `x̄ ≥ ½`. -/
  hx0 : 1 / 2 ≤ x
  /-- `x̄ ≤ C₀`. -/
  hxC : x ≤ C0
  /-- `C₀ = ½ + α₀`. -/
  hC0 : C0 = 1 / 2 + α0
  /-- `α₀ > 0`. -/
  hα0 : 0 < α0
  /-- `C₀ < q̲`. -/
  hCh : C0 < h
  /-- `q̲ < q'`. -/
  hhq : h < q
  /-- `q' < 1`. -/
  hq1 : q < 1
  /-- `3q̲² > C₀(1 + 2q̲²)`. -/
  h3 : C0 * (1 + 2 * h ^ 2) < 3 * h ^ 2
  /-- `2L₋α₀(1 − q'²) ≥ q'`. -/
  h4 : q ≤ 2 * Lm * α0 * (1 - q ^ 2)
  /-- `L₊α₀(1 − q̲²)² ≤ q̲(1 − C₀)(1 − q'²)`. -/
  h5 : Lp * α0 * (1 - h ^ 2) ^ 2 ≤ h * (1 - C0) * (1 - q ^ 2)
  /-- `L₋ > 0`. -/
  hLm : 0 < Lm
  /-- `L₊ ≥ 0`. -/
  hLp : 0 ≤ Lp
  /-- `L₊ ≤ L₋`. -/
  hLpm : Lp ≤ Lm

/-- `g(η) = (α₀/(1 − q'²)) min{L₋(η − q'), L₊(η − q')}`. -/
noncomputable def gD (q Lm Lp α0 η : ℝ) : ℝ := α0 / (1 - q ^ 2) * min (Lm * (η - q)) (Lp * (η - q))

/-- One move: `Π(x̄; η, η') ≤ Π(x̄; q', η') − g(η)` for `η ∈ (q̲, 1)` and `η' ∈ [q̲, 1)`, with
`η' ≤ q'` if `η < q'`. -/
theorem one_move (H : DHyp x C0 h q Lm Lp α0) {η η' : ℝ} (hη1 : h < η) (hη2 : η < 1) (hη'1 : h ≤ η')
    (hη'2 : η' < 1) (hlow : η < q → η' ≤ q) :
    PiF x η η' ≤ PiF x q η' - gD q Lm Lp α0 η := by
  obtain ⟨hx0, hxC, hC0e, hα0, hCh, hhq, hq1, h3, h4, h5, hLm, hLp, hLpm⟩ := H
  have hC0 : 0 < C0 := by linarith
  have hC1 : C0 < 1 := by linarith
  have hh0 : 0 < h := by linarith
  have hq0 : 0 < q := by linarith
  have hq2 : 0 < 1 - q ^ 2 := by nlinarith
  have hη'sq : η' ^ 2 < 1 := by nlinarith
  rcases lt_trichotomy η q with hlt | heq | hgt
  · -- move up: the slope is at most `L₋α₀/(1 − q'²)`
    have hη'q := hlow hlt
    obtain ⟨ξ, hξ, hd⟩ := PiF_mvt (x := x) hη'sq (by linarith) hlt hq1
    have hmu := mu_upper (e := ξ) (η' := η') hx0 hxC hC0 hCh hhq.le hq1 h3 h4
        (by linarith [hξ.1]) hξ.2.le
      hη'1 hη'q
    have hmin : min (Lm * (η - q)) (Lp * (η - q)) = Lm * (η - q) :=
      min_eq_left (by nlinarith)
    unfold gD; rw [hmin]
    have : α0 / (1 - q ^ 2) * (Lm * (η - q)) = Lm * α0 / (1 - q ^ 2) * (η - q) := by ring
    rw [this]
    nlinarith
  · subst heq; unfold gD; simp
  · -- move down: the slope is at least `L₊α₀/(1 − q'²)`
    obtain ⟨ξ, hξ, hd⟩ := PiF_mvt (x := x) hη'sq (by linarith) hgt hη2
    have hmu := mu_lower (x := x) (e := ξ) (η' := η') (by linarith) hxC hC0 hCh hq1 h3 hC1 h5
      (by linarith [hξ.1]) (by linarith [hξ.2]) hη'1 hη'2 hq0
    have hmin : min (Lm * (η - q)) (Lp * (η - q)) = Lp * (η - q) :=
      min_eq_right (by nlinarith)
    unfold gD; rw [hmin]
    have : α0 / (1 - q ^ 2) * (Lp * (η - q)) = Lp * α0 / (1 - q ^ 2) * (η - q) := by ring
    rw [this]
    nlinarith

/-- Both moves: `Π(x̄; η_i, η_j) ≤ Π(x̄; q', q') − g(η_i) − g(η_j)` for `η_i, η_j ∈ (q̲, 1)`. -/
theorem two_moves (H : DHyp x C0 h q Lm Lp α0) {a b : ℝ} (ha1 : h < a) (ha2 : a < 1) (hb1 : h < b)
    (hb2 : b < 1) : PiF x a b ≤ PiF x q q - gD q Lm Lp α0 a - gD q Lm Lp α0 b := by
  have hhq := H.hhq
  have hq1 := H.hq1
  by_cases hc : a < q ∧ q < b
  · have s1 := one_move H hb1 hb2 ha1.le ha2 (fun h' => absurd hc.2 (not_lt.mpr h'.le))
    have s2 := one_move H ha1 ha2 hhq.le hq1 (fun _ => le_refl q)
    rw [PiF_comm x b a, PiF_comm x q a] at s1
    linarith
  · have s1 := one_move H ha1 ha2 hb1.le hb2 (fun h' => by
      by_contra hb; push Not at hb; exact hc ⟨h', hb⟩)
    have s2 := one_move H hb1 hb2 hhq.le hq1 (fun _ => le_refl q)
    rw [PiF_comm x q b] at s1
    linarith

end moves

/-! ## Lemma C.5 (b) -/

section partd
variable {N : ℕ} (xs : E4) (x : Fin N → E4)

/-- `ε_i = (u_i − min{L₋(x_{i*} − q'), L₊(x_{i*} − q')})₊`. -/
noncomputable def epsD (q Lm Lp : ℝ) (u : Fin N → ℝ) (i : Fin N) : ℝ :=
  max (u i - min (Lm * (inner ℝ (x i) xs - q)) (Lp * (inner ℝ (x i) xs - q))) 0

/-- **Lemma C.5 (b).** Let `L₋ > 0`, `L₋ ≥ L₊ ≥ 0`, `v' > 0`, `q̲ = q' − v'/L₋` and `C₀ = ½ + α₀`,
and suppose `C₀ < q̲ < q'`, `3q̲² > C₀(1 + 2q̲²)`, `2L₋α₀(1 − q'²) ≥ q'` and
`L₊α₀(1 − q̲²)² ≤ q̲(1 − C₀)(1 − q'²)`, and that `(q̲, 7, α₀)` and `(q', 6, α₀v')` pass the count
test. Then `Σ_i (1 − ε_i/v')₊ ≤ 6`, where `ε_i = (u_i − min{L₋(x_{i*} − q'), L₊(x_{i*} − q')})₊`.
(Here `q̲` is `hs`, for any number `N` of points, with the Tammes values `TammesValues` as a
hypothesis.) -/
theorem lem_counts_d (hT : TammesValues) {u : Fin N → ℝ} {α0 : ℝ} (hH : CountHyp xs x u α0)
    {Lm Lp v q hs C0 : ℝ} (hLm : 0 < Lm) (hLpm : Lp ≤ Lm) (hLp : 0 ≤ Lp) (hv : 0 < v)
    (hhs : hs = q - v / Lm) (hC0 : C0 = 1 / 2 + α0) (hCh : C0 < hs) (hhq : hs < q)
    (h3 : C0 * (1 + 2 * hs ^ 2) < 3 * hs ^ 2) (h4 : q ≤ 2 * Lm * α0 * (1 - q ^ 2))
    (h5 : Lp * α0 * (1 - hs ^ 2) ^ 2 ≤ hs * (1 - C0) * (1 - q ^ 2))
    (h7 : CountTest hs 7 α0) (h6 : CountTest q 6 (α0 * v)) :
    ∑ i, max (1 - epsD xs x q Lm Lp u i / v) 0 ≤ 6 := by
  have hb := lem_counts_b xs x hT hH h7
  obtain ⟨hxs, hx, hu0, hsum, hcos, hα0, hlt⟩ := hH
  obtain ⟨-, hq0, -, -, hq1, hA0, hAθ, hAB, htest⟩ := h6
  have hq2 : 0 < 1 - q ^ 2 := by nlinarith
  have heps0 : ∀ i, 0 ≤ epsD xs x q Lm Lp u i := fun i => le_max_right _ _
  have hterm : ∀ i, max (1 - epsD xs x q Lm Lp u i / v) 0 ≤ 1 := fun i => by
    apply max_le _ zero_le_one
    have := div_nonneg (heps0 i) hv.le; linarith
  -- a point with `x_{i*} ≤ q̲` contributes nothing
  have hzero : ∀ i, ¬ (hs < inner ℝ (x i) xs) → max (1 - epsD xs x q Lm Lp u i / v) 0 = 0 := by
    intro i hi
    push Not at hi
    apply max_eq_right
    have h1 : Lm * (inner ℝ (x i) xs - q) ≤ -v := by
      have : Lm * (hs - q) = -v := by rw [hhs]; field_simp; ring
      nlinarith
    have h2 : v ≤ epsD xs x q Lm Lp u i := by
      unfold epsD
      have := min_le_left (Lm * (inner ℝ (x i) xs - q)) (Lp * (inner ℝ (x i) xs - q))
      have := hu0 i
      exact le_trans (by linarith) (le_max_left _ _)
    have : 1 ≤ epsD xs x q Lm Lp u i / v := by rw [le_div_iff₀ hv]; linarith
    linarith
  set F := Finset.univ.filter (fun i => hs < inner ℝ (x i) xs) with hF
  have hsplit : ∑ i, max (1 - epsD xs x q Lm Lp u i / v) 0 = ∑ i ∈ F,
      max (1 - epsD xs x q Lm Lp u i / v) 0 := by
    rw [hF, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with h
    · rfl
    · exact hzero i h
  rw [hsplit]
  have hcard : F.card ≤ 7 := by exact_mod_cast hb
  rcases Nat.lt_or_ge F.card 7 with hlt7 | hge7
  · calc ∑ i ∈ F, max (1 - epsD xs x q Lm Lp u i / v) 0 ≤ ∑ i ∈ F, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = F.card := by simp
      _ ≤ 6 := by exact_mod_cast Nat.lt_succ_iff.mp hlt7
  have h7c : F.card = 7 := le_antisymm hcard hge7
  by_cases hz : ∃ i ∈ F, max (1 - epsD xs x q Lm Lp u i / v) 0 = 0
  · obtain ⟨i0, hi0, hz0⟩ := hz
    rw [← Finset.add_sum_erase F _ hi0, hz0, zero_add]
    calc ∑ i ∈ F.erase i0, max (1 - epsD xs x q Lm Lp u i / v) 0 ≤ ∑ i ∈ F.erase i0, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = (F.erase i0).card := by simp
      _ = 6 := by rw [Finset.card_erase_of_mem hi0, h7c]; norm_num
  push Not at hz
  have hpos : ∀ i ∈ F, 0 < 1 - epsD xs x q Lm Lp u i / v := by
    intro i hi
    have := hz i hi
    by_contra hc; push Not at hc
    exact this (max_eq_right hc)
  have hsum_eq : ∑ i ∈ F, max (1 - epsD xs x q Lm Lp u i / v) 0 =
      7 - (∑ i ∈ F, epsD xs x q Lm Lp u i) / v := by
    rw [Finset.sum_congr rfl fun i hi => max_eq_left (hpos i hi).le, Finset.sum_sub_distrib,
      ← Finset.sum_div]
    simp [h7c]
  by_cases hsv : ∑ i ∈ F, epsD xs x q Lm Lp u i ≤ v
  · exfalso
    -- seven points with `x_{i*} > q̲` and marks `ε_i/v'`: the proof of Lemma C.4 (a) for
    -- `(q', 6, α₀v')`
    set e := F.equivFin with he
    set f : Fin (6 + 1) → Fin N := fun a => (e.symm (Fin.cast h7c.symm a) : Fin N) with hf
    have hfF : ∀ a, f a ∈ F := fun a => (e.symm (Fin.cast h7c.symm a)).2
    have hfinj : Function.Injective f := by
      intro a b hab
      have := Subtype.ext hab
      have := e.symm.injective this
      exact Fin.cast_injective _ this
    have hηi : ∀ a, hs < inner ℝ (x (f a)) xs := fun a => (Finset.mem_filter.mp (hfF a)).2
    have hηi' : ∀ a, hs < inner ℝ xs (x (f a)) := fun a => by rw [real_inner_comm]; exact hηi a
    have hη1 : ∀ a, inner ℝ xs (x (f a)) < 1 := fun a => by rw [real_inner_comm]; exact hlt _
    have hs0 : 0 < hs := by linarith
    have hη2 : ∀ a, inner ℝ xs (x (f a)) ^ 2 < 1 := fun a => by nlinarith [hηi' a, hη1 a]
    obtain ⟨p, hp1, hp2⟩ := project xs hxs (fun a => x (f a)) (fun a => hx _) hη2
    have hsumF : ∑ a, epsD xs x q Lm Lp u (f a) = ∑ i ∈ F, epsD xs x q Lm Lp u i := by
      rw [← Finset.sum_coe_sort F]
      exact Fintype.sum_equiv ((finCongr h7c.symm).trans e.symm) _ _ (fun a => rfl)
    have hsum' : ∑ a, epsD xs x q Lm Lp u (f a) / v ≤ 1 := by
      rw [← Finset.sum_div, hsumF, div_le_one hv]; exact hsv
    have hB : 0 < Bcoef q (α0 * v) := div_pos (mul_pos hα0 hv) hq2
    apply core_count hT (Or.inl rfl) p hp1 (Acoef q) (Bcoef q (α0 * v))
      (fun a => epsD xs x q Lm Lp u (f a) / v) (fun a => div_nonneg (heps0 _) hv.le) hsum'
      _ hA0 hAθ hAB hB htest
    intro a b hab
    have hne : f a ≠ f b := fun h => hab (hfinj h)
    rw [hp2]
    have hxbar := hcos _ _ hne
    have hpair : u (f a) + u (f b) ≤ 1 := le_trans (pair_le_sum u hu0 hne) hsum
    set xb := 1 / 2 + α0 * (u (f a) + u (f b)) with hxb
    have hDH : DHyp xb C0 hs q Lm Lp α0 := by
      refine ⟨?_, ?_, hC0, hα0, hCh, hhq, hq1, h3, h4, h5, hLm, hLp, hLpm⟩
      · have := add_nonneg (hu0 (f a)) (hu0 (f b)); rw [hxb]; linarith [mul_nonneg hα0.le this]
      · rw [hxb, hC0]; linarith [mul_le_mul_of_nonneg_left hpair hα0.le]
    have hmv := two_moves hDH (hηi' a) (hη1 a) (hηi' b) (hη1 b)
    have hqq : PiF xb q q = Acoef q + α0 / (1 - q ^ 2) * (u (f a) + u (f b)) := by
      rw [PiF_same (by linarith)]
      unfold Acoef
      rw [hxb]
      field_simp; ring
    have hg : ∀ c, u (f c) - epsD xs x q Lm Lp u (f c) ≤
        min (Lm * (inner ℝ xs (x (f c)) - q)) (Lp * (inner ℝ xs (x (f c)) - q)) := by
      intro c
      unfold epsD
      rw [real_inner_comm (x (f c)) xs]
      have := le_max_left (u (f c) - min (Lm * (inner ℝ (x (f c)) xs - q))
        (Lp * (inner ℝ (x (f c)) xs - q))) 0
      linarith
    have hk : 0 < α0 / (1 - q ^ 2) := div_pos hα0 hq2
    have hga := mul_le_mul_of_nonneg_left (hg a) hk.le
    have hgb := mul_le_mul_of_nonneg_left (hg b) hk.le
    unfold gD at hmv
    calc PiF (inner ℝ (x (f a)) (x (f b))) (inner ℝ xs (x (f a))) (inner ℝ xs (x (f b)))
        ≤ PiF xb (inner ℝ xs (x (f a))) (inner ℝ xs (x (f b))) := PiF_mono_x hxbar
      _ ≤ Acoef q + Bcoef q (α0 * v) *
          (epsD xs x q Lm Lp u (f a) / v + epsD xs x q Lm Lp u (f b) / v) := by
        have e2 : Bcoef q (α0 * v) *
            (epsD xs x q Lm Lp u (f a) / v + epsD xs x q Lm Lp u (f b) / v) =
            α0 / (1 - q ^ 2) * (epsD xs x q Lm Lp u (f a) + epsD xs x q Lm Lp u (f b)) := by
          unfold Bcoef; field_simp
        rw [e2]
        linarith [hmv, hqq, hga, hgb]
  · push Not at hsv
    rw [hsum_eq]
    have : 1 < (∑ i ∈ F, epsD xs x q Lm Lp u i) / v := by rw [lt_div_iff₀ hv]; linarith
    linarith

end partd

end D4Packing.Radial
