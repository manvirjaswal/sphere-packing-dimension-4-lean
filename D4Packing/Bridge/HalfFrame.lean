/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Bridge.Roots
import D4Packing.Bridge.Attain
import D4Packing.Bridge.Inputs

/-!
# Lemma D.5: half-frames

Half-frames (12 roots of `D₄`, one from each opposite pair), the quantity `E_all`, and Lemma D.5,
proved from Lemma D.4 (taken as the hypothesis `LemGramframe`) applied to the 24 rows `±v_i` and
`±u_i`. Also `t_0` and `L_lim` of Section D.3, with the bound on the right side of (D.4) that they
give (`fullerror_le`).
-/

namespace D4Packing.Bridge
open Finset
noncomputable section

theorem sum_sum_eq_two_lt {n : ℕ} (f : Fin n → Fin n → ℝ) (hf : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j, f i j = 2 * (∑ i, ∑ j, if i < j then f i j else 0) + ∑ i, f i i := by
  have h1 : ∑ i : Fin n, ∑ j : Fin n, (if j < i then f i j else 0)
      = ∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hf j i]
  have h2 : ∑ i : Fin n, ∑ j : Fin n, (if i = j then f i j else 0) = ∑ i, f i i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have h3 : ∀ i j : Fin n, f i j = (if i < j then f i j else 0) + (if j < i then f i j else 0)
      + (if i = j then f i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.not_gt, h.ne]
    · simp [h]
    · simp [h, h.not_gt, h.ne']
  calc ∑ i, ∑ j, f i j
      = ∑ i, ∑ j, ((if i < j then f i j else 0) + (if j < i then f i j else 0)
          + (if i = j then f i j else 0)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h3 i j
    _ = 2 * (∑ i, ∑ j, if i < j then f i j else 0) + ∑ i, f i i := by
        simp only [Finset.sum_add_distrib]
        rw [h1, h2]
        ring

/-- A half-frame, given by the indices `ρ(0), …, ρ(11)` of its rows: 12 roots of `D₄`, one from each
opposite pair. -/
def IsHalfFrame (ρ : Fin 12 → Fin 24) : Prop := ∀ r : Fin 24, ∃! k, ρ k = r ∨ ρ k = negIdx r

/-- `E_all = Σ_{i<j} (⟨v_i, v_j⟩ − ⟨u_i, u_j⟩)²` for 12 vectors `v_i` and the half-frame with rows
`u_i = u_ρ(i)`. -/
def Eall (V : Fin 12 → E4) (ρ : Fin 12 → Fin 24) : ℝ :=
  ∑ k, ∑ l, if k < l then (inner ℝ (V k) (V l) - inner ℝ (root (ρ k)) (root (ρ l))) ^ 2 else 0

/-- `‖Ṽ − UO‖_F² = Σ_k |v_k − O u_ρ(k)|²`. -/
def fitErr (V : Fin 12 → E4) (ρ : Fin 12 → Fin 24) (O : O4) : ℝ := ∑ k, ‖V k - O (root (ρ k))‖ ^ 2

/-- The sign `+1` (false) or `−1` (true). -/
def sg (s : Bool) : ℝ := if s then -1 else 1

theorem sg_mul_self (s : Bool) : sg s * sg s = 1 := by cases s <;> simp [sg]

theorem abs_sg (s : Bool) : |sg s| = 1 := by cases s <;> simp [sg]

/-- The 24 root indices from a half-frame: `(k, false) ↦ ρ k`, `(k, true) ↦` the index of `−u_ρ(k)`.
-/
def hfMap (ρ : Fin 12 → Fin 24) : Fin 12 × Bool → Fin 24
  | (k, false) => ρ k
  | (k, true) => negIdx (ρ k)

theorem hfMap_injective {ρ : Fin 12 → Fin 24} (hρ : IsHalfFrame ρ) :
    Function.Injective (hfMap ρ) := by
  rintro ⟨k, s⟩ ⟨l, s'⟩ h
  have key : k = l := by
    cases s <;> cases s'
    · have h' : ρ k = ρ l := h
      exact (hρ (ρ k)).unique (Or.inl rfl) (Or.inl h'.symm)
    · have h' : ρ k = negIdx (ρ l) := h
      exact (hρ (ρ k)).unique (Or.inl rfl) (Or.inr (by rw [h', negIdx_negIdx]))
    · have h' : negIdx (ρ k) = ρ l := h
      exact (hρ (ρ l)).unique (Or.inr (by rw [← h', negIdx_negIdx])) (Or.inl rfl)
    · have h' : negIdx (ρ k) = negIdx (ρ l) := h
      have h'' : ρ k = ρ l := by
        have := congrArg negIdx h'
        rwa [negIdx_negIdx, negIdx_negIdx] at this
      exact (hρ (ρ k)).unique (Or.inl rfl) (Or.inl h''.symm)
  subst key
  cases s <;> cases s'
  · rfl
  · have h' : ρ k = negIdx (ρ k) := h
    exact absurd h'.symm (negIdx_ne _)
  · have h' : negIdx (ρ k) = ρ k := h
    exact absurd h' (negIdx_ne _)
  · rfl

/-- The bijection `Fin 12 × Bool ≃ Fin 24` of a half-frame. -/
def hfEquiv {ρ : Fin 12 → Fin 24} (hρ : IsHalfFrame ρ) : Fin 12 × Bool ≃ Fin 24 :=
  Equiv.ofBijective (hfMap ρ)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hfMap_injective hρ, by simp⟩)

theorem root_hfMap (ρ : Fin 12 → Fin 24) (k : Fin 12) (s : Bool) :
    root (hfMap ρ (k, s)) = sg s • root (ρ k) := by
  cases s
  · simp [hfMap, sg]
  · simp [hfMap, sg, root_negIdx]

theorem sum_prod_bool (g : Fin 12 → ℝ) : ∑ x : Fin 12 × Bool, g x.1 = 2 * ∑ k, g k := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [two_mul]

/-- **Lemma D.5.** Let the rows of `Ṽ` be unit vectors and `U` a half-frame, and put
`E_all = Σ_{i<j} (⟨v_i, v_j⟩ − ⟨u_i, u_j⟩)²`. If `E_all ≤ 9/2`, then
`min_O ‖Ṽ − UO‖_F² ≤ 3 − √(9 − 2E_all)`. (The first statement, with Lemma D.4 as a hypothesis and an
`O ∈ O(4)` attaining the bound in place of the minimum.) -/
theorem lem_halfframe (hG : LemGramframe) (V : Fin 12 → E4) (hV : ∀ k, ‖V k‖ = 1)
    (ρ : Fin 12 → Fin 24) (hρ : IsHalfFrame ρ) (hE : Eall V ρ ≤ 9 / 2) :
    ∃ O : O4, fitErr V ρ O ≤ 3 - Real.sqrt (9 - 2 * Eall V ρ) := by
  set G := hfEquiv hρ with hGdef
  set W : Fin 24 → E4 := fun r => sg (G.symm r).2 • V (G.symm r).1 with hWdef
  have hWG : ∀ k s, W (G (k, s)) = sg s • V k := fun k s => by
    simp only [hWdef, Equiv.symm_apply_apply]
  have hRG : ∀ k s, root (G (k, s)) = sg s • root (ρ k) := fun k s => root_hfMap ρ k s
  have hWunit : ∀ r, ‖W r‖ = 1 := fun r => by
    simp only [hWdef, norm_smul, Real.norm_eq_abs, abs_sg, hV, mul_one]
  -- the squared Gram error is 8 E_all
  set d : Fin 12 → Fin 12 → ℝ :=
    fun k l => (inner ℝ (V k) (V l) - inner ℝ (root (ρ k)) (root (ρ l))) ^ 2 with hd
  have hterm : ∀ x y : Fin 12 × Bool,
      (inner ℝ (W (G x)) (W (G y)) - inner ℝ (root ((1 : Equiv.Perm (Fin 24)) (G x)))
        (root ((1 : Equiv.Perm (Fin 24)) (G y)))) ^ 2 = d x.1 y.1 := by
    rintro ⟨k, s⟩ ⟨l, s'⟩
    simp only [Equiv.Perm.coe_one, id_eq, hWG, hRG, real_inner_smul_left, real_inner_smul_right, hd]
    have e1 := sg_mul_self s
    have e2 := sg_mul_self s'
    calc _ = (sg s * sg s) * (sg s' * sg s')
          * (inner ℝ (V k) (V l) - inner ℝ (root (ρ k)) (root (ρ l))) ^ 2 := by ring
      _ = _ := by rw [e1, e2]; ring
  have hGam : ∑ i, ∑ j, (inner ℝ (W i) (W j) - inner ℝ (root ((1 : Equiv.Perm (Fin 24)) i))
      (root ((1 : Equiv.Perm (Fin 24)) j))) ^ 2 = 8 * Eall V ρ := by
    rw [← Equiv.sum_comp G]
    have hin : ∀ x : Fin 12 × Bool, ∑ j, (inner ℝ (W (G x)) (W j)
        - inner ℝ (root ((1 : Equiv.Perm (Fin 24)) (G x))) (root ((1 : Equiv.Perm (Fin 24)) j))) ^ 2
        = 2 * ∑ l, d x.1 l := fun x => by
      rw [← Equiv.sum_comp G, Finset.sum_congr rfl fun y _ => hterm x y]
      exact sum_prod_bool (fun l => d x.1 l)
    rw [Finset.sum_congr rfl fun x _ => hin x]
    rw [sum_prod_bool (fun k => 2 * ∑ l, d k l)]
    have hsym : ∀ k l, d k l = d l k := fun k l => by
      simp only [hd]; rw [real_inner_comm (V k) (V l), real_inner_comm (root (ρ k)) (root (ρ l))]
    have hdiag : ∀ k, d k k = 0 := fun k => by
      simp only [hd]
      rw [inner_self_of_unit (hV k), inner_self_of_unit (norm_root _)]; norm_num
    have h2 := sum_sum_eq_two_lt d hsym
    rw [Finset.sum_congr rfl fun k _ => hdiag k] at h2
    simp only [Finset.sum_const_zero, add_zero] at h2
    rw [← Finset.mul_sum, h2]
    unfold Eall
    ring
  have hle : (∑ i, ∑ j, (inner ℝ (W i) (W j) - inner ℝ (root ((1 : Equiv.Perm (Fin 24)) i))
      (root ((1 : Equiv.Perm (Fin 24)) j))) ^ 2) ≤ 36 := by rw [hGam]; linarith
  have hgf := hG W 1 hWunit hle
  rw [hGam] at hgf
  obtain ⟨Q, hQ⟩ := tsig_attained W 1
  refine ⟨Q, ?_⟩
  have herr : err W 1 Q = 2 * fitErr V ρ Q := by
    unfold err fitErr
    rw [← Equiv.sum_comp G]
    have hx : ∀ x : Fin 12 × Bool, ‖W (G x) - Q (root ((1 : Equiv.Perm (Fin 24)) (G x)))‖ ^ 2
        = ‖V x.1 - Q (root (ρ x.1))‖ ^ 2 := by
      rintro ⟨k, s⟩
      simp only [Equiv.Perm.coe_one, id_eq, hWG, hRG, map_smul]
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_sg, one_mul]
    rw [Finset.sum_congr rfl fun x _ => hx x]
    exact sum_prod_bool (fun k => ‖V k - Q (root (ρ k))‖ ^ 2)
  have hsq : Real.sqrt (36 - 8 * Eall V ρ) = 2 * Real.sqrt (9 - 2 * Eall V ρ) := by
    rw [show (36 : ℝ) - 8 * Eall V ρ = 2 ^ 2 * (9 - 2 * Eall V ρ) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [← hQ, herr, hsq] at hgf
  linarith

/-- **Lemma D.5.** Let the rows of `Ṽ` be unit vectors and `U` a half-frame. Then `E_all ≤ L_lim`
implies `min_O ‖Ṽ − UO‖_F² ≤ t_0²`. (The second statement, for any `t_0` with `t_0² ≤ 3`, with
`L_lim = 3t_0² − t_0⁴/2` written out and an `O ∈ O(4)` attaining the bound.) -/
theorem lem_halfframe_lim (hG : LemGramframe) (V : Fin 12 → E4) (hV : ∀ k, ‖V k‖ = 1)
    (ρ : Fin 12 → Fin 24)
    (hρ : IsHalfFrame ρ) (t0 : ℝ) (_ht : t0 ^ 2 ≤ 3) (hE : Eall V ρ ≤ 3 * t0 ^ 2 - t0 ^ 4 / 2) :
    ∃ O : O4, fitErr V ρ O ≤ t0 ^ 2 := by
  have h92 : Eall V ρ ≤ 9 / 2 := by nlinarith [sq_nonneg (t0 ^ 2 - 3)]
  obtain ⟨O, hO⟩ := lem_halfframe hG V hV ρ hρ h92
  refine ⟨O, hO.trans ?_⟩
  have h1 : 3 - t0 ^ 2 ≤ Real.sqrt (9 - 2 * Eall V ρ) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  linarith

/-- `t_0 = ½(√(2R² − 2Σ̄) − √(2Σ̄))` (Section D.3, before Lemma D.5). -/
def tzero (R2 Sb : ℝ) : ℝ := (Real.sqrt (2 * R2 - 2 * Sb) - Real.sqrt (2 * Sb)) / 2

/-- `L_lim = 3t_0² − t_0⁴/2`. -/
def Llim (R2 Sb : ℝ) : ℝ := 3 * tzero R2 Sb ^ 2 - tzero R2 Sb ^ 4 / 2

theorem tzero_nonneg {R2 Sb : ℝ} (h2 : Sb ≤ R2 / 2) : 0 ≤ tzero R2 Sb := by
  unfold tzero
  have : Real.sqrt (2 * Sb) ≤ Real.sqrt (2 * R2 - 2 * Sb) := Real.sqrt_le_sqrt (by linarith)
  linarith

theorem tzero_sq_le {R2 Sb : ℝ} (h1 : 0 ≤ Sb) (h2 : Sb ≤ R2 / 2) (hR : R2 ≤ 1) :
    tzero R2 Sb ^ 2 ≤ 3 := by
  have h0 := tzero_nonneg h2
  have hA : Real.sqrt (2 * R2 - 2 * Sb) ^ 2 = 2 * R2 - 2 * Sb := Real.sq_sqrt (by linarith)
  have hA0 := Real.sqrt_nonneg (2 * R2 - 2 * Sb)
  have hB0 := Real.sqrt_nonneg (2 * Sb)
  have hle : tzero R2 Sb ≤ Real.sqrt (2 * R2 - 2 * Sb) / 2 := by unfold tzero; linarith
  nlinarith

/-- The step before Lemma D.5: if `Σ ≤ Σ̄` and `Ψ ≤ t_0`, the right side `Ψ² + (Ψ + √(2Σ))²` of
(D.4) is at most `R²` (here `T` is `Ψ`). -/
theorem fullerror_le {R2 Sb S T : ℝ} (h1 : 0 ≤ Sb) (h2 : Sb ≤ R2 / 2) (_hS0 : 0 ≤ S) (hS : S ≤ Sb)
    (hT0 : 0 ≤ T) (hT : T ≤ tzero R2 Sb) : T ^ 2 + (T + Real.sqrt (2 * S)) ^ 2 ≤ R2 := by
  have hA : Real.sqrt (2 * R2 - 2 * Sb) ^ 2 = 2 * R2 - 2 * Sb := Real.sq_sqrt (by linarith)
  have hB : Real.sqrt (2 * Sb) ^ 2 = 2 * Sb := Real.sq_sqrt (by linarith)
  have hA0 := Real.sqrt_nonneg (2 * R2 - 2 * Sb)
  have hB0 := Real.sqrt_nonneg (2 * Sb)
  have hSS : Real.sqrt (2 * S) ≤ Real.sqrt (2 * Sb) := Real.sqrt_le_sqrt (by linarith)
  have hS0' := Real.sqrt_nonneg (2 * S)
  have ht := tzero_nonneg h2
  have e : tzero R2 Sb ^ 2 + (tzero R2 Sb + Real.sqrt (2 * Sb)) ^ 2 = R2 := by
    unfold tzero
    nlinarith
  have m1 : T ^ 2 ≤ tzero R2 Sb ^ 2 := pow_le_pow_left₀ hT0 hT 2
  have m2 : (T + Real.sqrt (2 * S)) ^ 2 ≤ (tzero R2 Sb + Real.sqrt (2 * Sb)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  linarith

end

end D4Packing.Bridge
