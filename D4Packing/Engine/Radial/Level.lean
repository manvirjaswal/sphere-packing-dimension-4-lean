/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib
import D4Packing.Engine.Radial.Radial

/-!
# Proposition E.5: the radial bound at the level 24

The rows `R°_r` (`rowDo`) and `R°_rl` (`rowPo`) of Section E.5, completed by terms that cancel on
the configurations with `Σ_y Γ(s_y) = 24`, and Proposition E.5 (`prop_level`): such configurations
are excluded (`level_excl`), and a continuity argument then gives `Σ_y K₁(s_y) < 24`. Lemma 4.1 (a)
is the hypothesis `MatZonalPSD`.
-/

namespace D4Packing.Radial
open Finset Matrix D4Packing.PackingBounds

variable {m : ℕ}

/-- `T_Γ = Σ_r n_r Γ(2h̲_r) − 24`. -/
def TG (C : RadClasses) (Γ : ℝ → ℝ) : ℝ := ∑ r : Fin 2, (C.n r : ℝ) * Γ (2 * C.hlo r) - 24

/-- `L = Γ(2h̲_r) − Γ(2h)` for the half-norm `h` with coordinate `ξ` in class `r`. -/
def LG (C : RadClasses) (Γ : ℝ → ℝ) (r : Fin 2) (ξ : ℝ) : ℝ := Γ (2 * C.hlo r) - Γ (2 * C.hOf r ξ)

/-- The row `R°_r`: the row `R_r` with `Γ(2h)` in place of `K₁(2h)` and the further term
`2(T_Γ − L)Ω_r(ξ)`. -/
def rowDo (C : RadClasses) (R : RadCert m) (Γ : ℝ → ℝ) (Ω : Fin 2 → ℝ → ℝ) (r : Fin 2) (i : ℕ)
    (ξ : ℝ) : ℝ :=
  rowD C R Γ r i ξ + 2 * (TG C Γ - LG C Γ r ξ) * Ω r ξ

/-- The row `R°_rl`: the row `R_rl` with the further terms `−L'Ω_r(ξ) − LΩ_l(ξ')`, where `L` and
`L'` belong to the first and the second point of the pair. -/
noncomputable def rowPo (C : RadClasses) (R : RadCert m) (Γ : ℝ → ℝ) (Ω : Fin 2 → ℝ → ℝ)
    (r l : Fin 2)
    (ξ ξ' x : ℝ) : ℝ :=
  rowP R r l ξ ξ' x - LG C Γ l ξ' * Ω r ξ - LG C Γ r ξ * Ω l ξ'

theorem sum_range_succ_eq_Icc (g : ℕ → ℝ) : ∀ n : ℕ, ∑ i ∈ range n, g (i + 1) = ∑ i ∈ Icc 1 n, g i
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_range_succ_eq_Icc g n, Finset.sum_Icc_succ_top (by omega)]

theorem sum_bstar (C : RadClasses) (R : RadCert m) :
    ∑ a : C.Pt, R.bstar (rank a) = (C.n0 : ℝ) * R.bstar 0 + ∑ i ∈ Icc 1 C.n1, R.bstar i := by
  rw [Fintype.sum_sum_type, ← sum_range_succ_eq_Icc]
  simp only [rank, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => R.bstar (i + 1)) C.n1]

/-- The step of the proof of Proposition E.5 where separation persists: raising two half-norms in
`[1, 1.32]` keeps two points at distance at least `2`. -/
theorem sep_mono (u v : E4) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {h h' H H' : ℝ} (h1 : 1 ≤ h)
    (h2 : h ≤ 1.32)
    (h1' : 1 ≤ h') (h2' : h' ≤ 1.32) (hH : h ≤ H) (hH' : h' ≤ H')
    (hs : 2 ≤ ‖(2 * h) • u - (2 * h') • v‖) : 2 ≤ ‖(2 * H) • u - (2 * H') • v‖ := by
  set c := inner ℝ u v with hc
  have expand : ∀ a b : ℝ, ‖(2 * a) • u - (2 * b) • v‖ ^ 2 =
      4 * (a ^ 2 + b ^ 2 - 2 * a * b * c) := by
    intro a b
    rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, hu, hv,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
    ring
  have hcb := abs_real_inner_le_norm u v
  rw [hu, hv, mul_one] at hcb
  have hc1 : c ≤ 1 := (abs_le.mp hcb).2
  have h0 : 1 ≤ h ^ 2 + h' ^ 2 - 2 * h * h' * c := by
    have := expand h h'
    have : (4 : ℝ) ≤ ‖(2 * h) • u - (2 * h') • v‖ ^ 2 := by
        nlinarith [norm_nonneg ((2 * h) • u - (2 * h') • v)]
    linarith
  have ha : 0 ≤ h - h' * c := by
    have key : 2 * h * (h - h' * c) = h ^ 2 - h' ^ 2 + (h ^ 2 + h' ^ 2 - 2 * h * h' * c) := by ring
    have pos : 0 < 2 * h * (h - h' * c) := by rw [key]; nlinarith
    by_contra hn; push_neg at hn
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℝ) ≤ 2 * h) hn.le
    linarith
  have hb : 0 ≤ h' - h * c := by
    have key : 2 * h' * (h' - h * c) = h' ^ 2 - h ^ 2 + (h ^ 2 + h' ^ 2 - 2 * h * h' * c) := by ring
    have pos : 0 < 2 * h' * (h' - h * c) := by rw [key]; nlinarith
    by_contra hn; push_neg at hn
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℝ) ≤ 2 * h') hn.le
    linarith
  set δ := H - h with hδ
  set δ' := H' - h' with hδ'
  have hδ0 : 0 ≤ δ := by linarith
  have hδ0' : 0 ≤ δ' := by linarith
  have hq : 0 ≤ δ ^ 2 + δ' ^ 2 - 2 * δ * δ' * c := by
    have : δ ^ 2 + δ' ^ 2 - 2 * δ * δ' * c = (δ - δ') ^ 2 + 2 * (δ * δ') * (1 - c) := by ring
    rw [this]; have := mul_nonneg hδ0 hδ0'; nlinarith
  have hnew : 1 ≤ H ^ 2 + H' ^ 2 - 2 * H * H' * c := by
    have hHe : H = h + δ := by rw [hδ]; ring
    have hHe' : H' = h' + δ' := by rw [hδ']; ring
    rw [hHe, hHe']
    nlinarith [mul_nonneg hδ0 ha, mul_nonneg hδ0' hb]
  have := expand H H'
  have hN := norm_nonneg ((2 * H) • u - (2 * H') • v)
  nlinarith

variable (C : RadClasses)

/-- The first part of the proof of Proposition E.5: no admissible configuration has
`Σ_y Γ(s_y) = 24`. -/
theorem level_excl (hpos : MatZonalPSD) (hC : C.ok) (R : RadCert m) (hR : R.psd) (φ : Fin C.n1 → ℝ)
    (Γ : ℝ → ℝ) (Ω : Fin 2 → ℝ → ℝ)
    (hD0 : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, rowDo C R Γ Ω 0 0 ξ ≤ 0)
    (hD1 : ∀ i : Fin C.n1, ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
        φ i ≤ C.hOf 1 ξ → rowDo C R Γ Ω 1 (i.val + 1) ξ ≤ 0)
    (hP : ∀ (r l : Fin 2) (ξ ξ' x : ℝ), ξ ∈ Set.Icc (0 : ℝ) 1 → ξ' ∈ Set.Icc (0 : ℝ) 1 → -1 ≤ x →
      x ≤ kappaH (C.hOf r ξ) (C.hOf l ξ') → rowPo C R Γ Ω r l ξ ξ' x ≤ 0)
    (hlev : eV m ⬝ᵥ (R.M0 *ᵥ eV m) + ∑ a : C.Pt, R.bstar (rank a) + epsTotal C R < 24)
    (y : C.Pt → E4) (hy : Admissible C φ y) (h24 : ∑ a, Γ ‖y a‖ = 24) : False := by
  set ξ : C.Pt → ℝ := fun a => C.xiOf (cls a) (‖y a‖ / 2) with hξ
  set L : C.Pt → ℝ := fun a => LG C Γ (cls a) (ξ a) with hL
  set W : C.Pt → ℝ := fun a => Ω (cls a) (ξ a) with hW
  have h2 : ∀ a, 2 * C.hOf (cls a) (ξ a) = ‖y a‖ := by
    intro a; simp only [hξ, hOf_xiOf C hC]; ring
  have hcore := radial_core C hpos hC R hR φ Γ (fun a => 2 * (TG C Γ - L a) * W a)
    (fun a b => -(L b * W a) - L a * W b) y hy ?_ ?_
  · have hsumL : ∑ a, L a = TG C Γ := by
      simp only [hL, LG, h2, Finset.sum_sub_distrib, h24]
      rw [sum_cls C (fun r => Γ (2 * C.hlo r)), TG, Fin.sum_univ_two]
      simp [RadClasses.n]
    have hX : ∑ a, 2 * (TG C Γ - L a) * W a = 2 * TG C Γ * ∑ a, W a - 2 * ∑ a, L a * W a := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    have hYa : ∀ a, ∑ b ∈ univ.erase a, (-(L b * W a) - L a * W b)
        = -((∑ b, L b) * W a) - L a * ∑ b, W b + 2 * (L a * W a) := by
      intro a
      rw [Finset.sum_erase_eq_sub (mem_univ a), Finset.sum_sub_distrib, Finset.sum_neg_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    have hY : ∑ a, ∑ b ∈ univ.erase a, (-(L b * W a) - L a * W b)
        = -2 * ((∑ b, L b) * ∑ a, W a) + 2 * ∑ a, L a * W a := by
      rw [Finset.sum_congr rfl fun a _ => hYa a, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [hX, hY, hsumL, h24] at hcore
    linarith
  · intro a
    have hm := xiOf_mem C hC (cls a) (hy.2.1 a).1 (hy.2.1 a).2
    rcases a with i | i
    · have := hD0 _ hm
      simp only [rowDo] at this
      simpa [cls, rank, hL, hW, hξ] using this
    · have hf : φ i ≤ C.hOf 1 (C.xiOf 1 (‖y (Sum.inr i)‖ / 2)) := by
        rw [hOf_xiOf C hC]; exact hy.2.2 i
      have := hD1 i _ hm hf
      simp only [rowDo] at this
      simpa [cls, rank, hL, hW, hξ] using this
  · intro a b hab
    have hs := cos_sep (norm_pos_of_adm C hC hy a) (norm_pos_of_adm C hC hy b) (hy.1 a b hab)
    have := hP (cls a) (cls b) _ _ _ (xiOf_mem C hC (cls a) (hy.2.1 a).1 (hy.2.1 a).2)
      (xiOf_mem C hC (cls b) (hy.2.1 b).1 (hy.2.1 b).2) hs.1
      (by rw [hOf_xiOf C hC, hOf_xiOf C hC]; exact hs.2)
    simp only [rowPo] at this
    simp only [hL, hW, hξ]
    linarith

/-- **Proposition E.5.** Keep the classes, intervals, bounds `φ_i` and certificate of Proposition
E.4. Let `Γ` be a continuous function on the norms of the class intervals with `Γ ≥ K₁` there, and
let `Ω₀, Ω₁` be polynomials. Suppose that `R°_r ≤ 0` and `R°_rl ≤ 0` on the domains of Proposition
E.4; that `Σ_r n_r Γ(2h̄_r) < 24`; and that `eᵗM₀e + n₀β*₀ + Σ_{i=1}^{n₁} β*_i + 2 Σ_τ n_τ ε_τ < 24`
(E.3). Then every admissible configuration has `Σ_y K₁(s_y) < 24`. (The `Ω_r` are any functions;
Lemma 4.1 (a) is the hypothesis `hpos`, discharged in `Final.lean`; admissible is `Admissible`, as
in Proposition E.4.) -/
theorem prop_level (hpos : MatZonalPSD) (hC : C.ok) (R : RadCert m) (hR : R.psd)
    (φ : Fin C.n1 → ℝ) (Γ : ℝ → ℝ)
    (hΓc : ∀ r : Fin 2, ContinuousOn Γ (Set.Icc (2 * C.hlo r) (2 * C.hhi r)))
    (hΓK : ∀ r : Fin 2, ∀ s ∈ Set.Icc (2 * C.hlo r) (2 * C.hhi r), K1 s ≤ Γ s)
    (Ω : Fin 2 → ℝ → ℝ)
    (hD0 : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, rowDo C R Γ Ω 0 0 ξ ≤ 0)
    (hD1 : ∀ i : Fin C.n1, ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
        φ i ≤ C.hOf 1 ξ → rowDo C R Γ Ω 1 (i.val + 1) ξ ≤ 0)
    (hP : ∀ (r l : Fin 2) (ξ ξ' x : ℝ), ξ ∈ Set.Icc (0 : ℝ) 1 → ξ' ∈ Set.Icc (0 : ℝ) 1 → -1 ≤ x →
      x ≤ kappaH (C.hOf r ξ) (C.hOf l ξ') → rowPo C R Γ Ω r l ξ ξ' x ≤ 0)
    (htop : ∑ r : Fin 2, (C.n r : ℝ) * Γ (2 * C.hhi r) < 24)
    (hlev : eV m ⬝ᵥ (R.M0 *ᵥ eV m) + (C.n0 : ℝ) * R.bstar 0 + ∑ i ∈ Icc 1 C.n1, R.bstar i
      + 2 * ((C.n0.choose 2 : ℝ) * R.eps00 + ((C.n0 : ℝ) * C.n1) * R.eps01
        + (C.n1.choose 2 : ℝ) * R.eps11) < 24)
    (y : C.Pt → E4) (hy : Admissible C φ y) :
    ∑ a, K1 ‖y a‖ < 24 := by
  have hlev' : eV m ⬝ᵥ (R.M0 *ᵥ eV m) + ∑ a : C.Pt, R.bstar (rank a) + epsTotal C R < 24 := by
    rw [sum_bstar, epsTotal]; linarith
  by_contra hcon
  push_neg at hcon
  set u : C.Pt → E4 := fun a => unitv (y a) with hu
  have hne : ∀ a, y a ≠ 0 := fun a => norm_pos_iff.mp (norm_pos_of_adm C hC hy a)
  have hu1 : ∀ a, ‖u a‖ = 1 := fun a => norm_unitv (hne a)
  have hyu : ∀ a, y a = (2 * (‖y a‖ / 2)) • u a := by
    intro a
    simp only [hu, unitv, smul_smul]
    have : 2 * (‖y a‖ / 2) * ‖y a‖⁻¹ = 1 := by
      have := norm_pos_of_adm C hC hy a; field_simp
    rw [this, one_smul]
  have hbd : ∀ a, 1 ≤ ‖y a‖ / 2 ∧ ‖y a‖ / 2 ≤ 1.32 := by
    intro a
    have := hy.2.1 a; have := hC (cls a); constructor <;> linarith
  set ht : ℝ → C.Pt → ℝ := fun t a => (1 - t) * (‖y a‖ / 2) + t * C.hhi (cls a) with hht
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ a, ‖y a‖ / 2 ≤ ht t a ∧ ht t a ≤ C.hhi (cls a) := by
    intro t ht01 a
    have := hy.2.1 a
    obtain ⟨t0, t1⟩ := ht01
    simp only [hht]
    constructor <;> nlinarith
  set F : ℝ → ℝ := fun t => ∑ a, Γ (2 * ht t a) with hF
  have hF0 : 24 ≤ F 0 := by
    have : F 0 = ∑ a, Γ ‖y a‖ := by
      simp only [hF, hht]; refine Finset.sum_congr rfl fun a _ => ?_; congr 1; ring
    rw [this]
    refine le_trans hcon (Finset.sum_le_sum fun a _ => hΓK (cls a) _ ?_)
    have := hy.2.1 a
    constructor <;> linarith
  have hF1 : F 1 < 24 := by
    have : F 1 = ∑ r : Fin 2, (C.n r : ℝ) * Γ (2 * C.hhi r) := by
      simp only [hF, hht]
      have : ∀ a : C.Pt, Γ (2 * ((1 - 1) * (‖y a‖ / 2) + 1 * C.hhi (cls a))) =
          Γ (2 * C.hhi (cls a)) := by
        intro a; congr 1; ring
      simp only [this]
      rw [sum_cls C (fun r => Γ (2 * C.hhi r)), Fin.sum_univ_two]
      simp [RadClasses.n]
    rw [this]; exact htop
  have hcont : ContinuousOn F (Set.Icc 0 1) := by
    refine continuousOn_finset_sum _ fun a _ => ?_
    refine (hΓc (cls a)).comp (Continuous.continuousOn (by fun_prop)) ?_
    intro t ht01
    have := hmem t ht01 a
    have := hy.2.1 a
    constructor <;> linarith
  obtain ⟨t, ht01, hFt⟩ := intermediate_value_Icc' zero_le_one hcont ⟨hF1.le, hF0⟩
  set z : C.Pt → E4 := fun a => (2 * ht t a) • u a with hz
  have hzn : ∀ a, ‖z a‖ = 2 * ht t a := by
    intro a
    have := hmem t ht01 a; have := hbd a
    simp only [hz, norm_smul, hu1, mul_one, Real.norm_eq_abs]
    exact abs_of_nonneg (by linarith)
  have hzadm : Admissible C φ z := by
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab
      have hs := hy.1 a b hab
      rw [hyu a, hyu b] at hs
      have ha := hmem t ht01 a; have hb := hmem t ht01 b
      exact sep_mono (u a) (u b) (hu1 a) (hu1 b) (hbd a).1 (hbd a).2 (hbd b).1
          (hbd b).2 ha.1 hb.1 hs
    · intro a
      rw [hzn]
      have := hmem t ht01 a; have := hy.2.1 a
      constructor <;> linarith
    · intro i
      rw [hzn]
      have := hmem t ht01 (Sum.inr i); have := hy.2.2 i
      linarith
  have hz24 : ∑ a, Γ ‖z a‖ = 24 := by
    simp only [hzn]; exact hFt
  exact level_excl C hpos hC R hR φ Γ Ω hD0 hD1 hP hlev' z hzadm hz24

end D4Packing.Radial
