/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Bridge.Gap
import D4Packing.Bridge.FarError

/-!
# The bound (D.4) and gaps by method (i)

The inequality (D.4) of Section D.3, and the last step of method (i) of Section D.4: a transversal,
written with signs, whose Gram matrix is within `E_all ≤ L_lim` of that of a half-frame gives, by
Lemma D.5 and (D.4), a labeling sending the nearly antipodal pairs to opposite roots with error at
most `R²` in some orientation (`fit_not_far`), so that `e` is a gap when every transversal with
`Λ ≤ e` does so (`gap_of_fit`).
-/

namespace D4Packing.Bridge
open Finset
noncomputable section
open Classical

/-- The 24 points from a transversal: `(k, false) ↦ t k`, `(k, true) ↦` the partner of `t k`. -/
def trMap (W : Fin 24 → E4) (t : Fin 12 → Fin 24) : Fin 12 × Bool → Fin 24
  | (k, false) => t k
  | (k, true) => partner W (t k)

theorem trMap_injective {W : Fin 24 → E4} (hW : IsCode (318 / 625) W) (hperf : ∀ i, Matched W i)
    {t : Fin 12 → Fin 24} (ht : IsTransversal W t) : Function.Injective (trMap W t) := by
  rintro ⟨k, s⟩ ⟨l, s'⟩ h
  have key : k = l := by
    cases s <;> cases s'
    · have h' : t k = t l := h
      exact (ht (t k)).unique (Or.inl rfl) (Or.inl h'.symm)
    · have h' : t k = partner W (t l) := h
      exact (ht (t k)).unique (Or.inl rfl) (Or.inr (by rw [h', partner_partner hW]))
    · have h' : partner W (t k) = t l := h
      exact (ht (t l)).unique (Or.inr (by rw [← h', partner_partner hW])) (Or.inl rfl)
    · have h' : partner W (t k) = partner W (t l) := h
      have h'' : t k = t l := by
        have := congrArg (partner W) h'
        rwa [partner_partner hW, partner_partner hW] at this
      exact (ht (t k)).unique (Or.inl rfl) (Or.inl h''.symm)
  subst key
  cases s <;> cases s'
  · rfl
  · have h' : t k = partner W (t k) := h
    exact absurd h'.symm (partner_ne hW (hperf _))
  · have h' : partner W (t k) = t k := h
    exact absurd h' (partner_ne hW (hperf _))
  · rfl

/-- The labels: `(k, s) ↦` the root `±u_ρ(k)` with sign `(−1)^{s + η_k}`. -/
def labMap (ρ : Fin 12 → Fin 24) (η : Fin 12 → Bool) : Fin 12 × Bool → Fin 24 :=
  fun x => hfMap ρ (x.1, xor x.2 (η x.1))

theorem labMap_injective {ρ : Fin 12 → Fin 24} (hρ : IsHalfFrame ρ) (η : Fin 12 → Bool) :
    Function.Injective (labMap ρ η) := by
  rintro ⟨k, s⟩ ⟨l, s'⟩ h
  have h0 := hfMap_injective hρ h
  simp only [Prod.mk.injEq] at h0
  obtain ⟨h1, h2⟩ := h0
  subst h1
  have : s = s' := by
    revert h2
    cases s <;> cases s' <;> cases η k <;> simp
  rw [this]

theorem sg_xor (s e : Bool) : sg (xor s e) = sg s * sg e := by
  cases s <;> cases e <;> simp [sg]

theorem root_labMap (ρ : Fin 12 → Fin 24) (η : Fin 12 → Bool) (k : Fin 12) (s : Bool) :
    root (labMap ρ η (k, s)) = (sg s * sg (η k)) • root (ρ k) := by
  unfold labMap
  rw [root_hfMap, sg_xor]

theorem hfMap_not (ρ : Fin 12 → Fin 24) (k : Fin 12) (b : Bool) :
    hfMap ρ (k, !b) = negIdx (hfMap ρ (k, b)) := by
  cases b
  · rfl
  · simp [hfMap, negIdx_negIdx]

/-- **(D.4).** For every `O ∈ O(4)`, `‖Ṽ − UO‖_F² + ‖W′ − UO‖_F² ≤ Ψ² + (Ψ + √(2Σ))²`,
`Ψ = ‖Ṽ − UO‖_F`. (Here `Ṽ` has the rows `η_k w_{t(k)}` for a transversal `t` with signs `η` of a
code with a perfect matching, `U` is a half-frame, and the left side is written as the error in the
orientation `O` of the labeling that sends the rows of `Ṽ` to the rows of `U` and the partners to
their negatives, which sends the nearly antipodal pairs to opposite roots.) -/
theorem eq_fullerror {W : Fin 24 → E4} (hW : IsCode (318 / 625) W) (hperf : ∀ i, Matched W i)
    {t : Fin 12 → Fin 24} (ht : IsTransversal W t) (η : Fin 12 → Bool) {ρ : Fin 12 → Fin 24}
    (hρ : IsHalfFrame ρ) (O : O4) :
    ∃ σ : Equiv.Perm (Fin 24), (∀ i j, Strong W i j → Opposite (σ i) (σ j)) ∧
      err W σ O ≤ fitErr (fun k => sg (η k) • W (t k)) ρ O
        + (Real.sqrt (fitErr (fun k => sg (η k) • W (t k)) ρ O) +
            Real.sqrt (2 * SigmaW W)) ^ 2 := by
  set τ : Fin 12 × Bool ≃ Fin 24 := Equiv.ofBijective (trMap W t)
    ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨trMap_injective hW hperf ht, by simp⟩) with hτ
  set lab : Fin 12 × Bool ≃ Fin 24 := Equiv.ofBijective (labMap ρ η)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨labMap_injective hρ η, by simp⟩) with hlab
  set σ : Equiv.Perm (Fin 24) := τ.symm.trans lab with hσ
  have hστ : ∀ x, σ (τ x) = labMap ρ η x := fun x => by simp [hσ, hlab]
  have hτ0 : ∀ k, τ (k, false) = t k := fun k => rfl
  have hτ1 : ∀ k, τ (k, true) = partner W (t k) := fun k => rfl
  have hpart : ∀ k s, partner W (τ (k, s)) = τ (k, !s) := by
    intro k s
    cases s
    · rfl
    · show partner W (partner W (t k)) = t k
      exact partner_partner hW _
  refine ⟨σ, ?_, ?_⟩
  · intro i j hij
    obtain ⟨⟨k, s⟩, rfl⟩ := τ.surjective i
    have hj : j = τ (k, !s) := by rw [← hpart]; exact (partner_eq hW hij).symm
    rw [hj, hστ, hστ, opposite_iff]
    unfold labMap
    have : xor (!s) (η k) = !(xor s (η k)) := by cases s <;> cases η k <;> rfl
    simp only [this]
    exact hfMap_not ρ k _
  · set u : Fin 12 → E4 := fun k => O (root (ρ k)) with hu
    set a : Fin 12 → ℝ := fun k => ‖sg (η k) • W (t k) - u k‖ with ha
    set d : Fin 12 → ℝ := fun k => ‖W (partner W (t k)) + W (t k)‖ with hd
    have herr : err W σ O = ∑ k, (‖W (partner W (t k)) - O (root (labMap ρ η (k, true)))‖ ^ 2
        + ‖W (t k) - O (root (labMap ρ η (k, false)))‖ ^ 2) := by
      unfold err
      rw [← Equiv.sum_comp τ (fun i => ‖W i - O (root (σ i))‖ ^ 2), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fintype.sum_bool, hστ, hστ, hτ0, hτ1]
    have e0 : ∀ k, O (root (labMap ρ η (k, false))) = sg (η k) • u k := by
      intro k
      rw [root_labMap, map_smul]
      simp [sg, hu]
    have e1 : ∀ k, O (root (labMap ρ η (k, true))) = -(sg (η k) • u k) := by
      intro k
      rw [root_labMap, map_smul]
      show (sg true * sg (η k)) • u k = -(sg (η k) • u k)
      rw [show sg true = -1 from by simp [sg], neg_one_mul, neg_smul]
    have hA : ∀ k, ‖W (t k) - sg (η k) • u k‖ = a k := by
      intro k
      have : W (t k) - sg (η k) • u k = sg (η k) • (sg (η k) • W (t k) - u k) := by
        rw [smul_sub, smul_smul, sg_mul_self, one_smul]
      rw [this, norm_smul, Real.norm_eq_abs, abs_sg, one_mul]
    have hB : ∀ k, ‖W (partner W (t k)) - -(sg (η k) • u k)‖ ≤ d k + a k := by
      intro k
      have : W (partner W (t k)) - -(sg (η k) • u k)
          = (W (partner W (t k)) + W (t k)) - (W (t k) - sg (η k) • u k) := by abel
      rw [this, ← hA k]
      exact norm_sub_le _ _
    have hD : ∑ k, d k ^ 2 = 2 * SigmaW W := by
      have hs := sigma_eq_half_sum hW (partner W) (fun i => strong_partner (hperf i))
      have hre : ∑ i, (1 + inner ℝ (W i) (W (partner W i)))
          = ∑ k, 2 * (1 + inner ℝ (W (t k)) (W (partner W (t k)))) := by
        rw [← Equiv.sum_comp τ (fun i => 1 + inner ℝ (W i) (W (partner W i))),
            Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Fintype.sum_bool, hτ0, hτ1, partner_partner hW,
          real_inner_comm (W (t k)) (W (partner W (t k)))]
        ring
      have hdk : ∀ k, d k ^ 2 = 2 * (1 + inner ℝ (W (t k)) (W (partner W (t k)))) := by
        intro k
        simp only [hd]
        rw [norm_add_sq_real, hW.unit, hW.unit, real_inner_comm (W (t k)) (W (partner W (t k)))]
        ring
      rw [Finset.sum_congr rfl fun k _ => hdk k, ← hre, hs]
      ring
    have hfit : fitErr (fun k => sg (η k) • W (t k)) ρ O = ∑ k, a k ^ 2 := rfl
    have hCS := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin 12)) d a
    have hsa : Real.sqrt (∑ k, a k ^ 2) ^ 2 = ∑ k, a k ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _)
    have hsd : Real.sqrt (∑ k, d k ^ 2) ^ 2 = ∑ k, d k ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _)
    have hpt : ∀ k, ‖W (partner W (t k)) - O (root (labMap ρ η (k, true)))‖ ^ 2
        + ‖W (t k) - O (root (labMap ρ η (k, false)))‖ ^ 2
        ≤ (d k ^ 2 + 2 * (d k * a k) + a k ^ 2) + a k ^ 2 := by
      intro k
      rw [e0, e1, hA k]
      have h1 := hB k
      have h0 : 0 ≤ ‖W (partner W (t k)) - -(sg (η k) • u k)‖ := norm_nonneg _
      nlinarith
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin 12))) => hpt k
    rw [← herr] at hsum
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    rw [hfit, ← hD]
    nlinarith

/-- The last step of method (i) (Section D.4): if `0 ≤ Σ ≤ Σ̄ ≤ R²/2`, `R² ≤ 1`, and a transversal
with signs has `E_all ≤ L_lim` against a half-frame, then Lemma D.5 and (D.4) give a labeling
sending the nearly antipodal pairs to opposite roots with error at most `R²` in some orientation. -/
theorem fit_not_far (hG : LemGramframe) {W : Fin 24 → E4} (hW : IsCode (318 / 625) W)
    (hm : mStrong W = 12) {t : Fin 12 → Fin 24} (ht : IsTransversal W t) (η : Fin 12 → Bool)
    {ρ : Fin 12 → Fin 24} (hρ : IsHalfFrame ρ) {R2 Sb : ℝ} (h1 : 0 ≤ Sb)
    (h2 : Sb ≤ R2 / 2) (hR : R2 ≤ 1)
    (hS : SigmaW W ≤ Sb) (hE : Eall (fun k => sg (η k) • W (t k)) ρ ≤ Llim R2 Sb) :
    ¬ FarAt R2 W := by
  intro hfar
  have hV : ∀ k, ‖(fun k => sg (η k) • W (t k)) k‖ = 1 := by
    intro k
    show ‖sg (η k) • W (t k)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_sg, one_mul, hW.unit]
  obtain ⟨O, hO⟩ := lem_halfframe_lim hG _ hV ρ hρ (tzero R2 Sb) (tzero_sq_le h1 h2 hR) hE
  obtain ⟨σ, hσ, herr⟩ := eq_fullerror hW (perfect_of_m12 hW hm) ht η hρ O
  have hf0 : 0 ≤ fitErr (fun k => sg (η k) • W (t k)) ρ O :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  have hT : Real.sqrt (fitErr (fun k => sg (η k) • W (t k)) ρ O) ≤ tzero R2 Sb :=
    (Real.sqrt_le_left (tzero_nonneg h2)).mpr hO
  have hfe := fullerror_le h1 h2 (SigmaW_nonneg hW) hS (Real.sqrt_nonneg _) hT
  rw [Real.sq_sqrt hf0] at hfe
  have := hfar σ hσ O
  linarith

/-- Method (i) gives a gap (Section D.4): if every transversal with `Λ ≤ e` of every code as in the
definition of a gap has, with some signs, `E_all ≤ L_lim` against some half-frame, then `e` is a gap
at `(Σ̄, R²)`. -/
theorem gap_of_fit (hG : LemGramframe) {e R2 Sb : ℝ} (h1 : 0 ≤ Sb) (h2 : Sb ≤ R2 / 2) (hR : R2 ≤ 1)
    (h : ∀ W : Fin 24 → E4, IsCode (318 / 625) W → mStrong W = 12 → SigmaW W ≤ Sb →
      ∀ t, IsTransversal W t → LamT W t ≤ e →
        ∃ (η : Fin 12 → Bool) (ρ : Fin 12 → Fin 24), IsHalfFrame ρ ∧
          Eall (fun k => sg (η k) • W (t k)) ρ ≤ Llim R2 Sb) : IsGap e Sb R2 := by
  intro W hW hm hS hfar t ht
  by_contra hle
  obtain ⟨η, ρ, hρ, hE⟩ := h W hW hm hS t ht (not_lt.mp hle)
  exact fit_not_far hG hW hm ht η hρ h1 h2 hR hS hE hfar

end

end D4Packing.Bridge
