/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Marked.TwoClass.SmallForms

/-!
# At most eight terms in the proof of Lemma 3.2

Unit vectors `x_i` of `ℝ⁴` with pairwise inner products at most `1/2` and
`607/1000 ≤ ⟨e, x_i⟩ < 1` number at most eight (`card_le_eight_of_cap`). As in the step "At most
nine terms" of the proof, the projections of the `x_i` to `e^⊥` have pairwise inner products at
most `1/4` (`proj_inner_le`). The proof then counts disjoint caps and gets at most nine; here a
Delsarte bound, from the positivity of the Chebyshev polynomials `U_1`, `U_2`, `U_3` of the inner
products on the unit sphere of `ℝ⁴` (`ZonalPSD`), gives at most eight (`card_le_eight`). Here `E`
denotes `ℝ⁴`.
-/

namespace D4Packing.CapLemma

open Finset

local notation "E" => EuclideanSpace ℝ (Fin 4)

theorem Uk1 (t : ℝ) : D4Packing.TwoClass.Uk 1 t = 2 * t := by simp [D4Packing.TwoClass.Uk]
theorem Uk2 (t : ℝ) :
    D4Packing.TwoClass.Uk 2 t = 4 * t ^ 2 - 1 := by simp [D4Packing.TwoClass.Uk]; ring
theorem Uk3 (t : ℝ) :
    D4Packing.TwoClass.Uk 3 t = 8 * t ^ 3 - 4 * t := by simp [D4Packing.TwoClass.Uk]; ring

/-- The Delsarte bound: at most eight unit vectors of `e^⊥` have pairwise inner products at most
`1/4`, by the positivity of `U_1`, `U_2`, `U_3` and the polynomial `(t − 1/4)(t + 7/10)²`. -/
theorem card_le_eight (hZ : D4Packing.TwoClass.ZonalPSD) {N : ℕ} (p : Fin N → E) (e : E)
    (he : ‖e‖ = 1) (hp : ∀ i, ‖p i‖ = 1) (horth : ∀ i, inner ℝ (p i) e = 0)
    (hpp : ∀ i j, i ≠ j → inner ℝ (p i) (p j) ≤ 1 / 4) : N ≤ 8 := by
  set t : Fin N → Fin N → ℝ := fun i j => inner ℝ (p i) (p j) with ht
  have tii : ∀ i, t i i = 1 := by
    intro i; simp only [ht, real_inner_self_eq_norm_sq, hp i]; norm_num
  -- the positivity of `U_1` and `U_3` on the vectors `p_i`
  have hA1 := hZ 1 le_rfl N p (fun _ => 1) hp
  have hA3 := hZ 3 (by norm_num) N p (fun _ => 1) hp
  simp only [one_mul, Uk1, Uk3] at hA1 hA3
  -- the positivity of `U_2` on `e, p_1, …, p_N`, with the weights `N/3, 1, …, 1`
  have hA2 := hZ 2 (by norm_num) (N + 1) (Fin.cons e p) (Fin.cons ((N : ℝ) / 3) (fun _ => 1))
    (by intro a; refine Fin.cases ?_ ?_ a <;> simp [he, hp])
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul, mul_one, Uk2,
    real_inner_self_eq_norm_sq, he] at hA2
  have he' : ∀ i, inner ℝ e (p i) = 0 := fun i => by rw [real_inner_comm]; exact horth i
  simp only [he', horth] at hA2
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hA2
  set S1 := ∑ i, ∑ j, t i j with hS1
  set S2 := ∑ i, ∑ j, t i j ^ 2 with hS2
  set S3 := ∑ i, ∑ j, t i j ^ 3 with hS3
  have h1 : 0 ≤ S1 := by
    have : ∑ i, ∑ j, 2 * t i j = 2 * S1 := by simp [hS1, Finset.mul_sum]
    have h : 0 ≤ ∑ i, ∑ j, 2 * t i j := hA1
    linarith
  have h3 : 0 ≤ 8 * S3 - 4 * S1 := by
    have : ∑ i, ∑ j, (8 * t i j ^ 3 - 4 * t i j) = 8 * S3 - 4 * S1 := by
      simp [hS1, hS3, Finset.mul_sum, Finset.sum_sub_distrib]
    have h : 0 ≤ ∑ i, ∑ j, (8 * t i j ^ 3 - 4 * t i j) := hA3
    linarith
  have h2 : (N : ℝ) ^ 2 / 3 ≤ S2 := by
    have e4 : ∑ x, ∑ y, 4 * inner ℝ (p x) (p y) ^ 2 = 4 * S2 := by
      simp only [hS2, ht, Finset.mul_sum]
    rw [e4] at hA2
    nlinarith [hA2]
  -- the polynomial `f(t) = (t − 1/4)(t + 7/10)²`
  set f : ℝ → ℝ := fun s => (s - 1 / 4) * (s + 7 / 10) ^ 2 with hf
  have hsum : ∑ i, ∑ j, f (t i j) = S3 + 23 / 20 * S2 + 7 / 50 * S1 - 49 / 400 * (N : ℝ) ^ 2 := by
    have : ∀ s, f s = s ^ 3 + 23 / 20 * s ^ 2 + 7 / 50 * s - 49 / 400 :=
        fun s => by simp only [hf]; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hS1, hS2, hS3]
    ring
  have hrow : ∀ i, ∑ j, f (t i j) ≤ 867 / 400 := by
    intro i
    calc ∑ j, f (t i j) ≤ ∑ j, (if j = i then (867 / 400 : ℝ) else 0) := by
          apply Finset.sum_le_sum
          intro j _
          by_cases hji : j = i
          · subst hji; simp only [tii, ite_true, hf]; norm_num
          · simp only [hji, ite_false, hf]
            have := hpp i j (Ne.symm hji)
            have h0 : 0 ≤ (t i j + 7 / 10) ^ 2 := sq_nonneg _
            nlinarith
      _ = 867 / 400 := by simp
  have hup : ∑ i, ∑ j, f (t i j) ≤ (N : ℝ) * (867 / 400) := by
    calc ∑ i, ∑ j, f (t i j) ≤ ∑ _i : Fin N, (867 / 400 : ℝ) := Finset.sum_le_sum (fun i _ =>
        hrow i)
      _ = (N : ℝ) * (867 / 400) := by simp
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have key : 313 / 1200 * (N : ℝ) ^ 2 ≤ (N : ℝ) * (867 / 400) := by nlinarith
  by_contra hcon
  push Not at hcon
  have h9 : (9 : ℝ) ≤ N := by exact_mod_cast hcon
  nlinarith

/-- The polynomial inequality behind `proj_inner_le`. -/
theorem proj_poly {a b : ℝ} (ha : 607 / 1000 ≤ a) (hb : 607 / 1000 ≤ b) (hab : a * b ≤ 1 / 2) :
    16 * (1 / 2 - a * b) ^ 2 ≤ (1 - a ^ 2) * (1 - b ^ 2) := by
  have hP : (607 / 1000) ^ 2 ≤ a * b := by nlinarith
  have hq : 0 ≤ (a ^ 2 - (607 / 1000) ^ 2) * (b ^ 2 - (607 / 1000) ^ 2) := by
    apply mul_nonneg <;> nlinarith
  have hr : 0 ≤ (a * b -
      (607 / 1000) ^ 2) * (1 / 2 - a * b) := mul_nonneg (by linarith) (by linarith)
  nlinarith [hq, hr]

/-- The unit vector along the projection `x − ⟨e, x⟩e` of `x` to `e^⊥`. -/
noncomputable def proj (e x : E) : E := ‖x - (inner ℝ e x) • e‖⁻¹ • (x - (inner ℝ e x) • e)

theorem proj_facts (e x : E) (he : ‖e‖ = 1) (hx : ‖x‖ = 1) (hx1 : inner ℝ e x < 1)
    (hx0 : -1 < inner ℝ e x) :
    ‖x - (inner ℝ e x) • e‖ ^ 2 = 1 - (inner ℝ e x) ^ 2 ∧ ‖proj e x‖ = 1 ∧ inner ℝ (proj e
        x) e = 0 := by
  set a := inner ℝ e x with ha
  have hn : ‖x - a • e‖ ^ 2 = 1 - a ^ 2 := by
    rw [@norm_sub_sq_real, norm_smul, inner_smul_right, real_inner_comm, ← ha, hx, he]
    simp only [Real.norm_eq_abs, mul_one, sq_abs]; ring
  have h2 : 0 < ‖x - a • e‖ ^ 2 := by rw [hn]; nlinarith
  have hpos : 0 < ‖x - a • e‖ := by
    rcases (norm_nonneg (x - a • e)).lt_or_eq with h | h
    · exact h
    · rw [← h] at h2; simp at h2
  refine ⟨hn, ?_, ?_⟩
  · unfold proj; rw [← ha, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  · unfold proj; rw [← ha, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he, real_inner_comm, ← ha]; ring

/-- The projections to `e^⊥` of two of the vectors have inner product at most `1/4` (the proof of
Lemma 3.2 bounds it by `φ(r₀, r₀) = 131551/631551`). -/
theorem proj_inner_le (e x y : E) (he : ‖e‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : inner ℝ x y ≤ 1 / 2) (ha : 607 / 1000 ≤ inner ℝ e x) (ha1 : inner ℝ e x < 1)
    (hb : 607 / 1000 ≤ inner ℝ e y) (hb1 : inner ℝ e y < 1) :
    inner ℝ (proj e x) (proj e y) ≤ 1 / 4 := by
  obtain ⟨hnx, -, -⟩ := proj_facts e x he hx ha1 (by linarith)
  obtain ⟨hny, -, -⟩ := proj_facts e y he hy hb1 (by linarith)
  set a := inner ℝ e x with hadef
  set b := inner ℝ e y with hbdef
  set u := x - a • e with hu
  set v := y - b • e with hv
  have huv : inner ℝ u v = inner ℝ x y - a * b := by
    simp only [hu, hv, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he]
    have h1 : inner ℝ x e = a := by rw [hadef, real_inner_comm]
    have h2 : inner ℝ e y = b := hbdef.symm
    rw [h1, h2]; ring
  have hupos : 0 < ‖u‖ := by
    rcases (norm_nonneg u).lt_or_eq with h | h
    · exact h
    · have : (0 : ℝ) < 1 - a ^ 2 := by nlinarith
      rw [← hnx, ← h] at this; simp at this
  have hvpos : 0 < ‖v‖ := by
    rcases (norm_nonneg v).lt_or_eq with h | h
    · exact h
    · have : (0 : ℝ) < 1 - b ^ 2 := by nlinarith
      rw [← hny, ← h] at this; simp at this
  have key : inner ℝ u v ≤ 1 / 4 * (‖u‖ * ‖v‖) := by
    rcases le_or_gt (inner ℝ u v) 0 with h | h
    · have : 0 ≤ ‖u‖ * ‖v‖ := by positivity
      linarith
    · have hab : a * b ≤ 1 / 2 := by linarith
      have hp := proj_poly ha hb hab
      have h16 : 16 * (inner ℝ u v) ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
        rw [mul_pow, hnx, hny]
        have : inner ℝ u v ≤ 1 / 2 - a * b := by linarith
        nlinarith
      have hn0 : 0 ≤ ‖u‖ * ‖v‖ := by positivity
      nlinarith
  have hpr : inner ℝ (proj e x) (proj e y) = (‖u‖⁻¹ * ‖v‖⁻¹) * inner ℝ u v := by
    simp only [proj, ← hadef, ← hbdef, ← hu, ← hv, real_inner_smul_left,
        real_inner_smul_right]; ring
  rw [hpr]
  have hprod : 0 < ‖u‖ * ‖v‖ := mul_pos hupos hvpos
  rw [← mul_inv, inv_mul_le_iff₀ hprod]
  linarith

/-- The step "At most nine terms" of the proof of Lemma 3.2, in the stronger form of at most eight
(through `proj_inner_le` and `card_le_eight`). -/
theorem card_le_eight_of_cap (hZ : D4Packing.TwoClass.ZonalPSD) {m : ℕ} (x : Fin m → E)
    (hx : ∀ i, ‖x i‖ = 1) (hxx : ∀ i j, i ≠ j → inner ℝ (x i) (x j) ≤ 1 / 2) (e : E)
    (he : ‖e‖ = 1) (I : Finset (Fin m))
    (hI : ∀ i ∈ I, 607 / 1000 ≤ inner ℝ e (x i) ∧ inner ℝ e (x i) < 1) : I.card ≤ 8 := by
  set σ := I.equivFin.symm
  have hσ : ∀ k, (σ k : Fin m) ∈ I := fun k => (σ k).2
  refine card_le_eight hZ (fun k => proj e (x (σ k))) e he ?_ ?_ ?_
  · intro k
    exact (proj_facts e (x (σ k)) he (hx _) (hI _ (hσ k)).2 (by linarith [(hI _ (hσ k)).1])).2.1
  · intro k
    exact (proj_facts e (x (σ k)) he (hx _) (hI _ (hσ k)).2 (by linarith [(hI _ (hσ k)).1])).2.2
  · intro k l hkl
    have hne : (σ k : Fin m) ≠ σ l := by
      intro h; exact hkl (σ.injective (Subtype.ext h))
    exact proj_inner_le e _ _ he (hx _) (hx _) (hxx _ _ hne) (hI _ (hσ k)).1 (hI _ (hσ k)).2
      (hI _ (hσ l)).1 (hI _ (hσ l)).2

end D4Packing.CapLemma
