/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Voronoi.Models
import D4Packing.Voronoi.OmegaGeo

/-!
# The pieces of orders of two and three sites, in coordinates

For Lemma 2.3 with two and three sites: the profiles of the unions of flags, of their cones at
`x₀`, and of the cones of their faces, for an orthonormal frame `e₁` or `e₁, e₂` of a subspace `D`
and apex directions in `D^⊥`. No hypothesis.
-/

namespace D4Packing.Voronoi

open MeasureTheory Metric Set Real D4Packing.CellBounds D4Packing.PackingBounds

noncomputable section

variable {D : Submodule ℝ E4}

theorem split_eq {d d' w w' : E4} (hd : d ∈ D) (hd' : d' ∈ D) (hw : w ∈ Dᗮ) (hw' : w' ∈ Dᗮ)
    (h : d + w = d' + w') : d = d' ∧ w = w' := by
  have hv : d - d' = w' - w := by
    rw [sub_eq_sub_iff_add_eq_add, h, add_comm]
  have h0 : inner ℝ (d - d') (d - d') = 0 := by
    conv_lhs => arg 3; rw [hv]
    exact Submodule.inner_right_of_mem_orthogonal (D.sub_mem hd hd') (Dᗮ.sub_mem hw' hw)
  have h1 : d = d' := sub_eq_zero.1 (inner_self_eq_zero.1 h0)
  subst h1
  exact ⟨rfl, add_left_cancel h⟩

/-- The points of `D^⊥` that lie in a set `Γ ⊆ ℝ⁴`. -/
def dirSet (D : Submodule ℝ E4) (Γ : Set E4) : Set Dᗮ := {w | (w : E4) ∈ Γ}

theorem norm_coe_perp (w : Dᗮ) : ‖(w : E4)‖ = ‖w‖ := rfl

theorem dir_smul {w : Dᗮ} {t : ℝ} (ht : 0 < t) : ‖t • w‖⁻¹ • (t • w) = ‖w‖⁻¹ • w := by
  rw [norm_smul, Real.norm_of_nonneg ht.le, smul_smul, mul_inv]
  congr 1
  field_simp

/-! ### Two sites -/

section One

variable {x0 e1 : E4} {h ρ : ℝ} {Γ : Set E4}

/-- The union over the apex directions `e ∈ Γ` of the flags `conv{x₀, x₀ + h e₁, x₀ + h e₁ + ρ e}`
of an order of two sites. -/
def U1 (x0 e1 : E4) (h ρ : ℝ) (Γ : Set E4) : Set E4 := ⋃ e ∈ Γ, flagS x0 (h • e1) (ρ • e) 0 0

variable (he1 : e1 ∈ D) (hn1 : ‖e1‖ = 1) (hh : 0 < h) (hρ : 0 < ρ)
  (hΓ : ∀ e ∈ Γ, ‖e‖ = 1 ∧ e ∈ Dᗮ)
include he1 hn1 hh hρ hΓ

theorem mem_U1 (c : ℝ) (w : Dᗮ) (hw : w ≠ 0) :
    c • e1 + (w : E4) ∈ shift x0 (U1 x0 e1 h ρ Γ) ↔
      (c, ‖w‖) ∈ {q : ℝ × ℝ | q.2 * h ≤ ρ * q.1 ∧ q.1 ≤ h} ∧ ‖w‖⁻¹ • w ∈ dirSet D Γ := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have e1ne : e1 ≠ 0 := fun h0 => by rw [h0, norm_zero] at hn1; exact zero_ne_one hn1
  simp only [shift, U1, mem_setOf_eq, mem_iUnion, exists_prop, mem_flagS_iff, dirSet]
  constructor
  · rintro ⟨e, he, L1, L2, L3, L4, h0, h43, h32, h21, h1, heq⟩
    obtain ⟨hen, heW⟩ := hΓ e he
    have h2 : c • e1 + (w : E4) = L1 • h • e1 + L2 • ρ • e := by
      simpa only [smul_zero, add_zero, add_assoc, add_right_inj] using heq
    obtain ⟨hd, hww⟩ := split_eq (D.smul_mem c he1) (D.smul_mem _ (D.smul_mem _ he1)) w.2
      (Dᗮ.smul_mem _ (Dᗮ.smul_mem _ heW)) h2
    have hL2 : 0 ≤ L2 := h0.trans (h43.trans h32)
    have hc : c = L1 * h := by
      rw [smul_smul] at hd
      exact smul_left_injective ℝ e1ne hd
    have hnw : ‖w‖ = L2 * ρ := by
      rw [← norm_coe_perp, hww, norm_smul, norm_smul, hen, Real.norm_of_nonneg hL2,
        Real.norm_of_nonneg hρ.le, mul_one]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hnw, hc]
      nlinarith [mul_pos hρ hh]
    · rw [hc]
      nlinarith
    · have hcoe : ((‖w‖⁻¹ • w : Dᗮ) : E4) = e := by
        rw [Submodule.coe_smul, hww, smul_smul, smul_smul, hnw]
        have : L2 * ρ ≠ 0 := by rw [← hnw]; exact hwn.ne'
        rw [show (L2 * ρ)⁻¹ * L2 * ρ = (L2 * ρ)⁻¹ * (L2 * ρ)
            by ring, inv_mul_cancel₀ this, one_smul]
      rw [hcoe]
      exact he
  · rintro ⟨⟨hb, hch⟩, hs⟩
    refine ⟨_, hs, c / h, ‖w‖ / ρ, 0, 0, le_rfl, le_rfl, div_nonneg (norm_nonneg _) hρ.le, ?_,
      (div_le_one hh).2 hch, ?_⟩
    · rw [div_le_div_iff₀ hρ hh]
      linarith
    · have a1 : (c / h) • h • e1 = c • e1 := by rw [smul_smul, div_mul_cancel₀ c hh.ne']
      have a2 : (‖w‖ / ρ) • ρ • ((‖w‖⁻¹ • w : Dᗮ) : E4) = (w : E4) := by
        rw [Submodule.coe_smul, smul_smul, smul_smul]
        convert one_smul ℝ (w : E4) using 2
        field_simp
      rw [a1, a2]
      simp only [smul_zero, add_zero, add_assoc]

theorem mem_cone1 (c : ℝ) (w : Dᗮ) (hw : w ≠ 0) :
    c • e1 + (w : E4) ∈ cone0 (shift x0 (U1 x0 e1 h ρ Γ)) ∩ ball 0 1 ↔
      (c, ‖w‖) ∈ Q1 h ρ ∧ ‖w‖⁻¹ • w ∈ dirSet D Γ := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hpy : ‖c • e1 + (w : E4)‖ ^ 2 = c ^ 2 + ‖w‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, hn1, mul_one, Real.norm_eq_abs, sq_abs, norm_coe_perp,
      real_inner_smul_left, Submodule.inner_right_of_mem_orthogonal he1 w.2, mul_zero, mul_zero,
      add_zero]
  have hts : ∀ t : ℝ, t • (c • e1 + (w : E4)) = (t * c) • e1 + ((t • w : Dᗮ) : E4) := by
    intro t
    rw [Submodule.coe_smul, smul_add, smul_smul]
  have hball : c • e1 + (w : E4) ∈ ball (0 : E4) 1 ↔ c ^ 2 + ‖w‖ ^ 2 < 1 := by
    rw [mem_ball_zero_iff, ← hpy, sq_lt_one_iff₀ (norm_nonneg _)]
  rw [mem_inter_iff, hball]
  simp only [cone0, mem_setOf_eq, Q1]
  constructor
  · rintro ⟨⟨t, ht, hmem⟩, hb⟩
    have htw : t • w ≠ 0 := smul_ne_zero ht.ne' hw
    rw [hts, mem_U1 he1 hn1 hh hρ hΓ _ _ htw, dir_smul ht, norm_smul, Real.norm_of_nonneg ht.le]
      at hmem
    obtain ⟨⟨hb1, _⟩, hs⟩ := hmem
    have hb1' : ‖w‖ * h ≤ ρ * c := by nlinarith
    have hc : 0 < c := by
      by_contra hc
      have hc' : c ≤ 0 := not_lt.1 hc
      nlinarith [mul_pos hwn hh]
    exact ⟨⟨hc, hwn, hb1', hb⟩, hs⟩
  · rintro ⟨⟨hc, _, hb1, hb⟩, hs⟩
    refine ⟨⟨h / c, by positivity, ?_⟩, hb⟩
    have htw : (h / c) • w ≠ 0 := smul_ne_zero (by positivity) hw
    rw [hts, mem_U1 he1 hn1 hh hρ hΓ _ _ htw, dir_smul (by positivity), norm_smul,
      Real.norm_of_nonneg (by positivity)]
    refine ⟨⟨?_, ?_⟩, hs⟩
    · have : h / c * ‖w‖ * h ≤ h / c * (ρ * c) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hb1 (by positivity)
      calc h / c * ‖w‖ * h ≤ h / c * (ρ * c) := this
        _ = ρ * (h / c * c) := by ring
    · rw [div_mul_cancel₀ h hc.ne']

end One

theorem coord2 {e1 e2 : E4} (hn1 : ‖e1‖ = 1) (hn2 : ‖e2‖ = 1) (h12 : inner ℝ e1 e2 = 0)
    {a b a' b' : ℝ} (h : a • e1 + b • e2 = a' • e1 + b' • e2) : a = a' ∧ b = b' := by
  have h21 : inner ℝ e2 e1 = (0 : ℝ) := by rw [real_inner_comm]; exact h12
  have s1 : inner ℝ e1 e1 = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hn1]; norm_num
  have s2 : inner ℝ e2 e2 = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hn2]; norm_num
  have i1 := congrArg (fun z => inner ℝ e1 z) h
  have i2 := congrArg (fun z => inner ℝ e2 z) h
  simp only [inner_add_right, real_inner_smul_right, s1, s2, h12, h21] at i1 i2
  constructor <;> linarith

theorem norm_sq_frame2 {e1 e2 : E4} (hn1 : ‖e1‖ = 1) (hn2 : ‖e2‖ = 1) (h12 : inner ℝ e1 e2 = 0)
    (he1 : e1 ∈ D) (he2 : e2 ∈ D) (a b : ℝ) (w : Dᗮ) :
    ‖a • e1 + b • e2 + (w : E4)‖ ^ 2 = a ^ 2 + b ^ 2 + ‖w‖ ^ 2 := by
  have hD : a • e1 + b • e2 ∈ D := D.add_mem (D.smul_mem a he1) (D.smul_mem b he2)
  rw [norm_add_sq_real, Submodule.inner_right_of_mem_orthogonal hD w.2, norm_coe_perp,
    norm_add_sq_real, norm_smul, norm_smul, hn1, hn2, real_inner_smul_left, real_inner_smul_right,
    h12, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
  ring

/-! ### Three sites -/

section Two

variable {x0 e1 e2 : E4} {h f2 ρ : ℝ} {Γ : Set E4}

/-- The union over the apex directions `e ∈ Γ` of the flags
`conv{x₀, x₀ + h e₁, x₀ + h e₁ + f₂ e₂, x₀ + h e₁ + f₂ e₂ + ρ e}` of an order of three sites. -/
def U2 (x0 e1 e2 : E4) (h f2 ρ : ℝ) (Γ : Set E4) : Set E4 :=
  ⋃ e ∈ Γ, flagS x0 (h • e1) (f2 • e2) (ρ • e) 0

variable (he1 : e1 ∈ D) (he2 : e2 ∈ D) (hn1 : ‖e1‖ = 1) (hn2 : ‖e2‖ = 1) (h12 : inner ℝ e1 e2 = 0)
  (hh : 0 < h) (h2 : 0 < f2) (hρ : 0 < ρ) (hΓ : ∀ e ∈ Γ, ‖e‖ = 1 ∧ e ∈ Dᗮ)
include he1 he2 hn1 hn2 h12 hh h2 hρ hΓ

theorem mem_U2 (a b : ℝ) (w : Dᗮ) (hw : w ≠ 0) :
    a • e1 + b • e2 + (w : E4) ∈ shift x0 (U2 x0 e1 e2 h f2 ρ Γ) ↔
      (‖w‖ * f2 ≤ ρ * b ∧ b * h ≤ f2 * a ∧ a ≤ h) ∧ ‖w‖⁻¹ • w ∈ dirSet D Γ := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  simp only [shift, U2, mem_setOf_eq, mem_iUnion, exists_prop, mem_flagS_iff, dirSet]
  constructor
  · rintro ⟨e, he, L1, L2, L3, L4, h0, h43, h32, h21, h1, heq⟩
    obtain ⟨hen, heW⟩ := hΓ e he
    have h2' : (a • e1 + b • e2) + (w : E4) = (L1 • h • e1 + L2 • f2 • e2) + L3 • ρ • e := by
      simpa only [smul_zero, add_zero, add_assoc, add_right_inj] using heq
    obtain ⟨hd, hww⟩ := split_eq (D.add_mem (D.smul_mem a he1) (D.smul_mem b he2))
      (D.add_mem (D.smul_mem _ (D.smul_mem _ he1)) (D.smul_mem _ (D.smul_mem _ he2))) w.2
      (Dᗮ.smul_mem _ (Dᗮ.smul_mem _ heW)) h2'
    rw [smul_smul, smul_smul] at hd
    obtain ⟨ha, hb⟩ := coord2 hn1 hn2 h12 hd
    have hL3 : 0 ≤ L3 := h0.trans h43
    have hnw : ‖w‖ = L3 * ρ := by
      rw [← norm_coe_perp, hww, norm_smul, norm_smul, hen, Real.norm_of_nonneg hL3,
        Real.norm_of_nonneg hρ.le, mul_one]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hnw, hb]
      nlinarith [mul_pos hρ h2]
    · rw [ha, hb]
      nlinarith [mul_pos h2 hh]
    · rw [ha]
      nlinarith
    · have hcoe : ((‖w‖⁻¹ • w : Dᗮ) : E4) = e := by
        rw [Submodule.coe_smul, hww, smul_smul, smul_smul, hnw]
        have : L3 * ρ ≠ 0 := by rw [← hnw]; exact hwn.ne'
        rw [show (L3 * ρ)⁻¹ * L3 * ρ = (L3 * ρ)⁻¹ * (L3 * ρ)
            by ring, inv_mul_cancel₀ this, one_smul]
      rw [hcoe]
      exact he
  · rintro ⟨⟨hb1, hb2, hb3⟩, hs⟩
    refine ⟨_, hs, a / h, b / f2, ‖w‖ / ρ, 0, le_rfl, div_nonneg (norm_nonneg _) hρ.le, ?_, ?_,
      (div_le_one hh).2 hb3, ?_⟩
    · rw [div_le_div_iff₀ hρ h2]
      linarith
    · rw [div_le_div_iff₀ h2 hh]
      linarith
    · have a1 : (a / h) • h • e1 = a • e1 := by rw [smul_smul, div_mul_cancel₀ a hh.ne']
      have a2 : (b / f2) • f2 • e2 = b • e2 := by rw [smul_smul, div_mul_cancel₀ b h2.ne']
      have a3 : (‖w‖ / ρ) • ρ • ((‖w‖⁻¹ • w : Dᗮ) : E4) = (w : E4) := by
        rw [Submodule.coe_smul, smul_smul, smul_smul]
        convert one_smul ℝ (w : E4) using 2
        field_simp
      rw [a1, a2, a3]
      simp only [smul_zero, add_zero, add_assoc]

theorem mem_cone2 (a b : ℝ) (w : Dᗮ) (hw : w ≠ 0) :
    a • e1 + b • e2 + (w : E4) ∈ cone0 (shift x0 (U2 x0 e1 e2 h f2 ρ Γ)) ∩ ball 0 1 ↔
      ((a, b), ‖w‖) ∈ Q2 h f2 ρ ∧ ‖w‖⁻¹ • w ∈ dirSet D Γ := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hts : ∀ t : ℝ, t • (a • e1 + b • e2 + (w : E4)) =
      (t * a) • e1 + (t * b) • e2 + ((t • w : Dᗮ) : E4) := by
    intro t
    rw [Submodule.coe_smul, smul_add, smul_add, smul_smul, smul_smul]
  have hball : a • e1 + b • e2 + (w : E4) ∈ ball (0 : E4) 1 ↔ a ^ 2 + b ^ 2 + ‖w‖ ^ 2 < 1 := by
    rw [mem_ball_zero_iff, ← norm_sq_frame2 hn1 hn2 h12 he1 he2, sq_lt_one_iff₀ (norm_nonneg _)]
  rw [mem_inter_iff, hball]
  simp only [cone0, mem_setOf_eq, Q2]
  constructor
  · rintro ⟨⟨t, ht, hmem⟩, hb⟩
    have htw : t • w ≠ 0 := smul_ne_zero ht.ne' hw
    rw [hts, mem_U2 he1 he2 hn1 hn2 h12 hh h2 hρ hΓ _ _ _ htw, dir_smul ht, norm_smul,
      Real.norm_of_nonneg ht.le] at hmem
    obtain ⟨⟨hb1, hb2, _⟩, hs⟩ := hmem
    have hb1' : ‖w‖ * f2 ≤ ρ * b := by nlinarith
    have hb2' : b * h ≤ f2 * a := by nlinarith
    have hbp : 0 < b := by
      by_contra hc
      have hc' : b ≤ 0 := not_lt.1 hc
      nlinarith [mul_pos hwn h2]
    have hap : 0 < a := by
      by_contra hc
      have hc' : a ≤ 0 := not_lt.1 hc
      nlinarith [mul_pos hbp hh]
    exact ⟨⟨hap, hbp, hb2', hwn.le, hb1', hb⟩, hs⟩
  · rintro ⟨⟨hap, hbp, hb2, _, hb1, hb⟩, hs⟩
    refine ⟨⟨h / a, by positivity, ?_⟩, hb⟩
    have htw : (h / a) • w ≠ 0 := smul_ne_zero (by positivity) hw
    rw [hts, mem_U2 he1 he2 hn1 hn2 h12 hh h2 hρ hΓ _ _ _ htw, dir_smul (by positivity), norm_smul,
      Real.norm_of_nonneg (by positivity)]
    have ht : 0 ≤ h / a := by positivity
    refine ⟨⟨?_, ?_, ?_⟩, hs⟩
    · calc h / a * ‖w‖ * f2 = h / a * (‖w‖ * f2) := by ring
        _ ≤ h / a * (ρ * b) := mul_le_mul_of_nonneg_left hb1 ht
        _ = ρ * (h / a * b) := by ring
    · calc h / a * b * h = h / a * (b * h) := by ring
        _ ≤ h / a * (f2 * a) := mul_le_mul_of_nonneg_left hb2 ht
        _ = f2 * (h / a * a) := by ring
    · rw [div_mul_cancel₀ h hap.ne']

/-- A set `A` of `n₀^⊥` lifted to `ℝ⁴` along `e₁`: the set `{t e₁ + a : 0 < t < 1, a ∈ A}`. -/
def liftB (n0 e1 : E4) (A : Set (perpSp n0)) : Set E4 :=
  {y | ∃ t ∈ Ioo (0 : ℝ) 1, ∃ a ∈ A, y = t • e1 + (a : E4)}

theorem mem_liftB_face (n0 q1 : E4) (hn0 : n0 = (2 * h) • e1) (a b : ℝ) (w : Dᗮ) (hw : w ≠ 0) :
    a • e1 + b • e2 + (w : E4) ∈
        liftB n0 e1 (coneSet n0 q1 (⋃ e ∈ Γ, faceF q1 (f2 • e2) (ρ • e) 0)) ↔
      ((a, b), ‖w‖) ∈ Q3 f2 ρ ∧ ‖w‖⁻¹ • w ∈ dirSet D Γ := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hperp : ∀ v : E4, v ∈ perpSp n0 ↔ inner ℝ e1 v = 0 := by
    intro v
    rw [perpSp, Submodule.mem_orthogonal_singleton_iff_inner_right, hn0, real_inner_smul_left,
      mul_eq_zero]
    have : (2 * h) ≠ 0 := by positivity
    tauto
  have hbw : b • e2 + (w : E4) ∈ perpSp n0 := by
    rw [hperp, inner_add_right, real_inner_smul_right, h12, mul_zero, zero_add]
    exact Submodule.inner_right_of_mem_orthogonal he1 w.2
  have hsplit : ∀ (t : ℝ) (v : perpSp n0), a • e1 + b • e2 + (w : E4) = t • e1 + (v : E4) ↔
      t = a ∧ (v : E4) = b • e2 + (w : E4) := by
    intro t v
    have hv := (hperp v).1 v.2
    constructor
    · intro he
      have i1 := congrArg (fun z => inner ℝ e1 z) he
      have s1 : inner ℝ e1 e1 = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hn1]; norm_num
      have hw1 : inner ℝ e1 (w : E4) = 0 := Submodule.inner_right_of_mem_orthogonal he1 w.2
      simp only [inner_add_right, real_inner_smul_right, s1, h12, hw1, hv] at i1
      have hta : t = a := by linarith
      subst hta
      refine ⟨rfl, ?_⟩
      have := he
      rw [add_assoc] at this
      exact (add_left_cancel this).symm
    · rintro ⟨rfl, hv'⟩
      rw [hv', add_assoc]
  have hface : ∀ s : ℝ, 0 < s → (q1 + s • (b • e2 + (w : E4)) ∈
      ⋃ e ∈ Γ, faceF q1 (f2 • e2) (ρ • e) 0 ↔
        (s * ‖w‖ * f2 ≤ ρ * (s * b) ∧ s * b ≤ f2) ∧ ‖w‖⁻¹ • w ∈ dirSet D Γ) := by
    intro s hs
    have hsw : s • w ≠ 0 := smul_ne_zero hs.ne' hw
    have hns : ‖s • w‖ = s * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg hs.le]
    simp only [faceF, mem_iUnion, exists_prop, mem_face_iff, dirSet, mem_setOf_eq]
    constructor
    · rintro ⟨e, he, L, M, N, hN, hNM, hML, hL1, heq⟩
      obtain ⟨hen, heW⟩ := hΓ e he
      have h2' : (s * b) • e2 + ((s • w : Dᗮ) : E4) = L • f2 • e2 + M • ρ • e := by
        rw [Submodule.coe_smul, ← smul_smul, ← smul_add]
        simpa only [smul_zero, add_zero, add_assoc, add_right_inj] using heq
      obtain ⟨hd, hww⟩ := split_eq (D.smul_mem _ he2) (D.smul_mem _ (D.smul_mem _ he2)) (s • w).2
        (Dᗮ.smul_mem _ (Dᗮ.smul_mem _ heW)) h2'
      have e2ne : e2 ≠ 0 := fun h0 => by rw [h0, norm_zero] at hn2; exact zero_ne_one hn2
      rw [smul_smul] at hd
      have hb : s * b = L * f2 := smul_left_injective ℝ e2ne hd
      have hM : 0 ≤ M := hN.trans hNM
      have hnw : s * ‖w‖ = M * ρ := by
        rw [← hns, ← norm_coe_perp, hww, norm_smul, norm_smul, hen, Real.norm_of_nonneg hM,
          Real.norm_of_nonneg hρ.le, mul_one]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [hnw, hb]
        nlinarith [mul_pos hρ h2]
      · rw [hb]
        nlinarith
      · have hcoe : ((‖s • w‖⁻¹ • (s • w) : Dᗮ) : E4) = e := by
          rw [Submodule.coe_smul, hww, smul_smul, smul_smul, hns, hnw]
          have : M * ρ ≠ 0 := by rw [← hnw]; exact (mul_pos hs hwn).ne'
          rw [show (M * ρ)⁻¹ * M * ρ = (M * ρ)⁻¹ * (M * ρ) by ring, inv_mul_cancel₀ this,
            one_smul]
        rw [dir_smul hs] at hcoe
        rw [hcoe]
        exact he
    · rintro ⟨⟨hb1, hb2⟩, hsd⟩
      refine ⟨_, hsd, s * b / f2, s * ‖w‖ / ρ, 0, le_rfl, div_nonneg (by positivity) hρ.le, ?_,
        (div_le_one h2).2 hb2, ?_⟩
      · rw [div_le_div_iff₀ hρ h2]
        linarith
      · have a2 : (s * b / f2) • f2 • e2 = (s * b) • e2 := by
          rw [smul_smul, div_mul_cancel₀ _ h2.ne']
        have a3 : (s * ‖w‖ / ρ) • ρ • ((‖w‖⁻¹ • w : Dᗮ) : E4) = s • (w : E4) := by
          rw [Submodule.coe_smul, smul_smul, smul_smul]
          congr 1
          field_simp
        rw [a2, a3]
        simp only [smul_zero, zero_smul, add_zero, smul_add, smul_smul, add_assoc]
  simp only [liftB, mem_setOf_eq, Q3, coneSet]
  constructor
  · rintro ⟨t, ht, v, ⟨hv1, s, hs, hvK⟩, he⟩
    obtain ⟨rfl, hv⟩ := (hsplit t v).1 he
    rw [hv] at hvK
    have hv1' : ‖b • e2 + (w : E4)‖ < 1 := by rw [← hv]; exact hv1
    rw [hface s hs] at hvK
    obtain ⟨⟨hb1, _⟩, hsd⟩ := hvK
    have hb1' : ‖w‖ * f2 ≤ ρ * b := by nlinarith
    have hbp : 0 < b := by
      by_contra hc
      have hc' : b ≤ 0 := not_lt.1 hc
      nlinarith [mul_pos hwn h2]
    have hn := norm_sq_frame2 hn1 hn2 h12 he1 he2 0 b w
    rw [zero_smul, zero_add] at hn
    have : ‖b • e2 + (w : E4)‖ ^ 2 < 1 := by
      rw [sq_lt_one_iff₀ (norm_nonneg _)]; exact hv1'
    exact ⟨⟨ht.1, ht.2, hbp, hwn.le, hb1', by nlinarith⟩, hsd⟩
  · rintro ⟨⟨ha0, ha1, hbp, _, hb1, hb⟩, hsd⟩
    refine ⟨a, ⟨ha0, ha1⟩, ⟨b • e2 + (w : E4), hbw⟩, ⟨?_, f2 / b, by positivity, ?_⟩, ?_⟩
    · have hn := norm_sq_frame2 hn1 hn2 h12 he1 he2 0 b w
      rw [zero_smul, zero_add] at hn
      change ‖b • e2 + (w : E4)‖ < 1
      rw [← sq_lt_one_iff₀ (norm_nonneg _), hn]
      linarith
    · change q1 + (f2 / b) • (b • e2 + (w : E4)) ∈ _
      rw [hface _ (by positivity)]
      refine ⟨⟨?_, ?_⟩, hsd⟩
      · calc f2 / b * ‖w‖ * f2 = f2 / b * (‖w‖ * f2) := by ring
          _ ≤ f2 / b * (ρ * b) := mul_le_mul_of_nonneg_left hb1 (by positivity)
          _ = ρ * (f2 / b * b) := by ring
      · rw [div_mul_cancel₀ f2 hbp.ne']
    · rw [add_assoc]

end Two

/-! ### The face cone of two sites -/

/-- The cone at `q₁` over the face of the flags of an order of two sites, the union of the
segments `[q₁, q₁ + ρ e]` for `e ∈ Γ`, cut by the unit ball, has the volume of
`{t e : e ∈ Γ, 0 < t < 1}`. -/
theorem volume_coneSet_one {n0 q1 : E4} (hn0 : n0 ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) {Γ : Set E4}
    (hΓ : ∀ e ∈ Γ, ‖e‖ = 1 ∧ e ∈ perpSp n0) :
    volume (coneSet n0 q1 (⋃ e ∈ Γ, faceF q1 (ρ • e) 0 0)) =
      volume {w : perpSp n0 | ∃ e ∈ Γ, ∃ t ∈ Ioo (0 : ℝ) 1, (w : E4) = t • e} := by
  haveI : Nontrivial (perpSp n0) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_perpSp hn0]; norm_num)
  set S := {w : perpSp n0 | ∃ e ∈ Γ, ∃ t ∈ Ioo (0 : ℝ) 1, (w : E4) = t • e} with hS
  have h1 : coneSet n0 q1 (⋃ e ∈ Γ, faceF q1 (ρ • e) 0 0) ⊆ S ∪ {0} := by
    intro w hw
    by_cases h0 : w = 0
    · exact Or.inr h0
    left
    obtain ⟨hw1, t, ht, hK⟩ := hw
    simp only [faceF, mem_iUnion, exists_prop, mem_face_iff] at hK
    obtain ⟨e, he, L, M, N, hN, hNM, hML, hL1, heq⟩ := hK
    have hen := (hΓ e he).1
    have h2 : t • (w : E4) = (L * ρ) • e := by
      rw [← smul_smul]
      simpa only [smul_zero, add_zero, add_right_inj] using heq
    have hwn : 0 < ‖w‖ := norm_pos_iff.2 h0
    have hL : 0 ≤ L := hN.trans (hNM.trans hML)
    have hnorm : t * ‖w‖ = L * ρ := by
      have := congrArg norm h2
      rw [norm_smul, norm_smul, hen, Real.norm_of_nonneg ht.le, Real.norm_of_nonneg
        (mul_nonneg hL hρ.le), mul_one] at this
      exact this
    refine ⟨e, he, ‖w‖, ⟨hwn, hw1⟩, ?_⟩
    have : (w : E4) = t⁻¹ • ((L * ρ) • e) := by
      rw [← h2, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    rw [this, smul_smul, ← hnorm, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
  have h2 : S ⊆ coneSet n0 q1 (⋃ e ∈ Γ, faceF q1 (ρ • e) 0 0) := by
    rintro w ⟨e, he, s, hs, hw⟩
    have hen := (hΓ e he).1
    refine ⟨?_, ρ, hρ, ?_⟩
    · change ‖(w : E4)‖ < 1
      rw [hw, norm_smul, hen, Real.norm_of_nonneg hs.1.le, mul_one]
      exact hs.2
    · simp only [faceF, mem_iUnion, exists_prop, mem_face_iff]
      refine ⟨e, he, s, 0, 0, le_rfl, le_rfl, hs.1.le, hs.2.le, ?_⟩
      rw [hw, smul_smul, smul_smul, mul_comm]
      simp only [smul_zero, zero_smul, add_zero]
  refine le_antisymm ?_ (measure_mono h2)
  calc volume (coneSet n0 q1 (⋃ e ∈ Γ, faceF q1 (ρ • e) 0 0)) ≤ volume (S ∪ {0}) := measure_mono h1
    _ ≤ volume S + volume ({0} : Set (perpSp n0)) := measure_union_le _ _
    _ = volume S := by rw [measure_singleton, add_zero]

/-- Lifting a set of `n₀^⊥` to `ℝ⁴` by the open unit segment along a unit vector `e₁` parallel to
`n₀` preserves volume. -/
theorem volume_liftB {n0 e1 : E4} (hn1 : ‖e1‖ = 1) (he : n0 ∈ Submodule.span ℝ {e1})
    (hn0 : n0 ≠ 0) (A : Set (perpSp n0)) : volume (liftB n0 e1 A) = volume A := by
  set K := Submodule.span ℝ {n0} with hK
  have e1ne : e1 ≠ 0 := fun h0 => by rw [h0, norm_zero] at hn1; exact zero_ne_one hn1
  have hKe : K = Submodule.span ℝ {e1} :=
    Submodule.eq_of_le_of_finrank_le (by rw [hK, Submodule.span_singleton_le_iff_mem]; exact he)
      (le_of_eq (by rw [hK, finrank_span_singleton hn0, finrank_span_singleton e1ne]))
  have me1 : e1 ∈ K := by rw [hKe]; exact Submodule.mem_span_singleton_self e1
  have hon : Orthonormal ℝ ![e1] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i; fin_cases j
    simp [real_inner_self_eq_norm_sq, hn1]
  obtain ⟨Φ, hΦ, hΦv⟩ := exists_frame_equiv (L := K) (n := 1) (finrank_span_singleton hn0) ![e1] hon
    (fun i => by fin_cases i; exact me1)
  set Φ1 : ℝ ≃ᵐ K := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans Φ with hΦ1
  have hΦ1m : MeasurePreserving Φ1 volume volume := hΦ.comp (volume_preserving_funUnique (Fin 1)
      ℝ).symm
  have hΦ1v : ∀ t : ℝ, ((Φ1 t : K) : E4) = t • e1 := by
    intro t
    have : Φ1 t = Φ (fun _ => t) := rfl
    rw [this, hΦv]
    simp
  have hseg : Φ1 ⁻¹' {k : K | ∃ t ∈ Ioo (0 : ℝ) 1, (k : E4) = t • e1} = Ioo 0 1 := by
    ext t
    rw [mem_preimage, mem_setOf_eq, hΦ1v]
    constructor
    · rintro ⟨s, hs, hst⟩
      have e1ne : e1 ≠ 0 := fun h0 => by rw [h0, norm_zero] at hn1; exact zero_ne_one hn1
      rw [smul_left_injective ℝ e1ne hst]
      exact hs
    · intro ht
      exact ⟨t, ht, rfl⟩
  have hpre : splitE K ⁻¹' liftB n0 e1 A = {k : K | ∃ t ∈ Ioo (0 : ℝ) 1, (k :
      E4) = t • e1} ×ˢ A := by
    ext ⟨k, a⟩
    simp only [mem_preimage, splitE_apply, liftB, mem_setOf_eq, mem_prod]
    constructor
    · rintro ⟨t, ht, a', ha', heq⟩
      have hte : t • e1 ∈ K := K.smul_mem t me1
      obtain ⟨h1, h2⟩ := split_eq (D := K) k.2 hte a.2 a'.2 heq
      have : a = a' := Subtype.ext h2
      subst this
      exact ⟨⟨t, ht, h1⟩, ha'⟩
    · rintro ⟨⟨t, ht, hk⟩, ha⟩
      exact ⟨t, ht, a, ha, by rw [hk]⟩
  rw [← (measurePreserving_splitE K).measure_preimage_equiv, hpre,
    show (volume : Measure (K × Kᗮ)) = (volume : Measure K).prod volume from rfl, Measure.prod_prod,
    ← hΦ1m.measure_preimage_equiv, hseg, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, one_mul]

end

end D4Packing.Voronoi
