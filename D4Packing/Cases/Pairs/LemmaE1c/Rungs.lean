/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.LemmaE1c.InnerLosses
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Lemma E.1 (c): the rungs

The polytope `Poly23` and the lower bound `F23` of the proof of Lemma E.1 (c), the vertex comparison
as a proposition (`Vertex23Check`), and one rung (`rung23`): with the certificate of Lemma 6.3 and
the vertex comparison, `m` outer points of norm at most `R_m` give `Σ K₁ < 24 − η_m`.
-/

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

/-- The polytope of the proof of Lemma E.1 (c) for `m = k + 2` outer points and the band `j`: the
points `(X, y)` with `j δ̄ ≤ X ≤ (j + 1) δ̄` (`δ̄ = 0.11525`), `0 ≤ y₁ ≤ … ≤ y_m ≤ R − 2.115246`,
the inequality of Lemma 6.6 `X/0.12162 + (y₁ + y₂ + 0.000492)/0.159 ≥ 1`, and
`X + 0.56 Σ_k y_k ≥ d`. -/
def Poly23 (k : ℕ) (R d : ℝ) (j : ℕ) : Set (ℝ × (Fin (k + 2) → ℝ)) :=
  {x | (j : ℝ) * 0.11525 ≤ x.1 ∧ x.1 ≤ ((j : ℝ) + 1) * 0.11525 ∧ (∀ t, 0 ≤ x.2 t) ∧
    (∀ t : Fin (k + 1), x.2 t.castSucc ≤ x.2 t.succ) ∧ (∀ t, x.2 t ≤ R - 2.115246) ∧
    1 ≤ x.1 / 0.12162 + (x.2 0 + x.2 1 + 0.000492) / 0.159 ∧ d ≤ x.1 + 0.56 * ∑ t, x.2 t}

/-- The lower bound for the losses at `(X, y)` in the band `j`:
`j(1 − K₁(2.11525)) + 1 − K₁(2 + X − j δ̄) + Σ_k (K₁(2.115246) − K₁(2.115246 + y_k))`. -/
noncomputable def F23 (k : ℕ) (j : ℕ) (x : ℝ × (Fin (k + 2) → ℝ)) : ℝ :=
  (j : ℝ) * (1 - K1 2.11525) + (1 - K1 (2 + (x.1 - (j : ℝ) * 0.11525))) +
    ∑ t, (K1 2.115246 - K1 (2.115246 + x.2 t))

/-- The vertex comparison of the proof of Lemma E.1 (c): for every band `j ≤ 22` with
`j(1 − K₁(2.11525)) ≤ (k + 2)K₁(2.115246) − 1 + 0.1` and every extreme point of `Poly23 k R d j`,
`F23` exceeds `(k + 2)K₁(2.115246) − 1 + η`; and `η ≤ 0.1`. -/
def Vertex23Check (k : ℕ) (R d η : ℝ) : Prop :=
  η ≤ 0.1 ∧ ∀ j : ℕ, j ≤ 22 → (j : ℝ) * (1 - K1 2.11525) ≤ ((k : ℝ) + 2) * K1 2.115246 - 1 + 0.1 →
    ∀ x ∈ (Poly23 k R d j).extremePoints ℝ, ((k : ℝ) + 2) * K1 2.115246 - 1 + η < F23 k j x

theorem poly23_closed (k : ℕ) (R d : ℝ) (j : ℕ) : IsClosed (Poly23 k R d j) := by
  unfold Poly23
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_le (by fun_prop) (by fun_prop)).inter
      ((isClosed_le (by fun_prop) (by fun_prop)).inter
    ((isClosed_iInter fun t => isClosed_le (by fun_prop) (by fun_prop)).inter
    ((isClosed_iInter fun t => isClosed_le (by fun_prop) (by fun_prop)).inter
    ((isClosed_iInter fun t => isClosed_le (by fun_prop) (by fun_prop)).inter
    ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))))))

theorem poly23_compact (k : ℕ) (R d : ℝ) (j : ℕ) : IsCompact (Poly23 k R d j) := by
  refine (isCompact_Icc (a := (((j : ℝ) * 0.11525), fun _ => (0 : ℝ)))
    (b := ((((j : ℝ) + 1) * 0.11525), fun _ => R - 2.115246))).of_isClosed_subset
        (poly23_closed k R d j) ?_
  intro x hx
  obtain ⟨h1, h2, h3, -, h5, -, -⟩ := hx
  exact ⟨⟨h1, fun t => h3 t⟩, ⟨h2, fun t => h5 t⟩⟩

theorem K1_mix {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hu : 2 ≤ u) (hv : 2 ≤ v) :
    K1 (a * u + b * v) ≤ a * K1 u + b * K1 v := by
  have := K1_convexOn.2 (Set.mem_Ici.2 hu) (Set.mem_Ici.2 hv) ha.le hb.le hab
  simpa only [smul_eq_mul] using this

theorem F23_concave (k : ℕ) (R d : ℝ) (j : ℕ) :
    ∀ x ∈ Poly23 k R d j, ∀ y ∈ Poly23 k R d j, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      a * F23 k j x + b * F23 k j y ≤ F23 k j (a • x + b • y) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx1, -, hx3, -⟩ := hx
  obtain ⟨hy1, -, hy3, -⟩ := hy
  unfold F23
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
  have e1 : 2 + (a * x.1 + b * y.1 - (j : ℝ) * 0.11525) =
      a * (2 + (x.1 - (j : ℝ) * 0.11525)) + b * (2 + (y.1 - (j : ℝ) * 0.11525)) := by
    have h1 : a * 2 + b * 2 = (2 : ℝ) := by rw [← add_mul, hab, one_mul]
    have h2 : a * ((j : ℝ) * 0.11525) + b * ((j : ℝ) * 0.11525) = (j : ℝ) * 0.11525 := by
        rw [← add_mul, hab, one_mul]
    linarith
  have k1 := K1_mix ha hb hab (u := 2 + (x.1 - (j : ℝ) * 0.11525))
      (v := 2 + (y.1 - (j : ℝ) * 0.11525))
    (by linarith) (by linarith)
  rw [← e1] at k1
  have k2 : ∀ t, K1 (2.115246 + (a * x.2 t + b * y.2 t)) ≤
      a * K1 (2.115246 + x.2 t) + b * K1 (2.115246 + y.2 t) := by
    intro t
    have e2 : 2.115246 + (a * x.2 t + b * y.2 t) =
        a * (2.115246 + x.2 t) + b * (2.115246 + y.2 t) := by
      have : a * 2.115246 + b * 2.115246 = (2.115246 : ℝ) := by rw [← add_mul, hab, one_mul]
      linarith
    rw [e2]; exact K1_mix ha hb hab (by linarith [hx3 t]) (by linarith [hy3 t])
  have k3 : ∑ t, K1 (2.115246 + (a * x.2 t + b * y.2 t)) ≤
      a * ∑ t, K1 (2.115246 + x.2 t) + b * ∑ t, K1 (2.115246 + y.2 t) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_le_sum fun t _ => k2 t
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at k3 ⊢
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith

theorem classes23 {m : ℕ} (y : Fin (23 + m) → E4) (hsep : Sep 2 y)
    (hin : ∀ i : Fin (23 + m), i.val < 23 → 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ ρ)
    (hout : ∀ i : Fin (23 + m), 23 ≤ i.val → ρ < ‖y i‖ ∧ ‖y i‖ < ζ) (R : ℝ) (hR : R ≤ 2.64)
        (hR2 : 2.115246 < R)
    (hR' : ∀ i : Fin (23 + m), 23 ≤ i.val → ‖y i‖ ≤ R) :
    Classes y (cls2 23) (f2 2 2.115246) (f2 2.11525 R) := by
  have hρ1 := ρ_gt
  have hρ2 := ρ_lt
  have hwin : ∀ i : Fin (23 + m),
      f2 2 2.115246 (cls2 23 i) ≤ ‖y i‖ ∧ ‖y i‖ ≤ f2 2.11525 R (cls2 23 i) := by
    intro i
    by_cases h : i.val < 23
    · have hc : cls2 (n := 23 + m) 23 i = 0 := by unfold cls2; rw [ite_eq_left h]
      rw [hc]; simp only [f2, ↓reduceIte]; exact ⟨(hin i h).1, by linarith [(hin i h).2]⟩
    · have hc : cls2 (n := 23 + m) 23 i = 1 := by unfold cls2; rw [ite_eq_right h]
      rw [hc]; simp only [f2, Fin.isValue, one_ne_zero, ↓reduceIte]
      exact ⟨by linarith [(hout i (by omega)).1], hR' i (by omega)⟩
  exact { sep := hsep
          win_lo := fun r => by unfold f2; split <;> norm_num
          win_le := fun r => by unfold f2; split <;> linarith
          win_hi := fun r => by unfold f2; split <;> linarith
          mem_lo := fun i => (hwin i).1
          mem_hi := fun i => (hwin i).2 }

/-- A rung of Lemma E.1 (c): for `m = k + 2` outer points all of norm at most `R`, `Σ K₁ < 24 − η`,
from the certificate of Lemma 6.6, the certificate of the system of Lemma 6.3 (steps `d` and
`d/0.56` from `2` and `2.115246`, windows `[2, 2.11525]` and `[2.115246, R]`) and
`Vertex23Check`. -/
theorem rung23 (k : ℕ) (R d η : ℝ) (hR : R ≤ 2.64) (hR2 : 2.115246 < R) (hd : 0 < d)
    (hd2 : d ≤ 23 * 0.11525)
    (C2302 : Check2302)
    (CS : ¬ StepSolvable (cls2 (n := 23 + (k + 2)) 23) (f2 2 2.115246) (f2 2.11525 R)
        (f2 d (d / 0.56)))
    (CV : Vertex23Check k R d η) : RungBound 23 (k + 2) η R := by
  intro Y hY hRY
  by_contra hc
  push Not at hc
  obtain ⟨y, hsep, hin, hout, hmem, hsum⟩ := family_of_inout Y hY
  rw [hsum] at hc
  have hρ1 := ρ_gt
  have hρ2 := ρ_lt
  have hout' : ∀ i : Fin (23 + (k + 2)),
      23 ≤ i.val → ‖y i‖ ≤ R := fun i hi => hRY _ (hmem i) (hout i hi).1
  -- the inner and the outer norms
  set s : Fin 23 → ℝ := fun i => ‖y (Fin.castAdd (k + 2) i)‖ with hs
  set o : Fin (k + 2) → ℝ := fun t => ‖y (Fin.natAdd 23 t)‖ with ho
  have hsin : ∀ i, 2 ≤ s i ∧ s i ≤ 2.11525 := fun i => by
    have := hin (Fin.castAdd (k + 2) i) (by simp)
    exact ⟨this.1, by linarith [this.2]⟩
  have hoout : ∀ t, ρ < o t ∧ o t ≤ R := fun t =>
    ⟨(hout (Fin.natAdd 23 t) (by simp)).1, hout' (Fin.natAdd 23 t) (by simp)⟩
  -- `L > 1` from the certificate of Lemma 6.3
  have hY' := classes23 y hsep hin hout R hR hR2 hout'
  have hdd : ∀ r, 0 < f2 d (d / 0.56) r := fun r => by unfold f2; split <;> positivity
  have hn : 1 ≤ ∑ i : Fin (23 + (k + 2)),
      stepH (f2 2 2.115246) (f2 2.11525 R) (f2 d (d / 0.56)) (cls2 23 i) := by
    rw [sum_cls2 (by omega) (stepH (f2 2 2.115246) (f2 2.11525 R) (f2 d (d / 0.56)))]
    unfold stepH f2
    simp only [↓reduceIte, Fin.isValue, one_ne_zero]
    have h1 : (1 : ℝ) ≤ 23 * min 1 ((2.11525 - 2) / d) := by
      rcases le_total 1 ((2.11525 - 2) / d) with h | h
      · rw [min_eq_left h]; norm_num
      · rw [min_eq_right h, mul_div_assoc', le_div_iff₀ hd]; linarith
    have h2 : (0 : ℝ) ≤ ((23 + (k + 2) - 23 : ℕ) : ℝ) * min 1 ((R - 2.115246) / (d / 0.56)) :=
      mul_nonneg (Nat.cast_nonneg _)
          (le_min (by norm_num) (div_nonneg (by linarith) (by positivity)))
    linarith
  have hL := steps_close y (cls2 23) _ _ _ hY' hdd hn CS
  unfold stepL at hL; rw [Fin.sum_univ_add] at hL
  have ec0 : ∀ i : Fin 23, cls2 (n := 23 + (k + 2)) 23 (Fin.castAdd (k + 2) i) = 0 := fun i => by
    unfold cls2; rw [ite_eq_left (by simp)]
  have ec1 : ∀ t : Fin (k + 2), cls2 (n := 23 + (k + 2)) 23 (Fin.natAdd 23 t) = 1 := fun t => by
    unfold cls2; rw [ite_eq_right (by simp)]
  simp only [ec0, ec1, f2, ↓reduceIte, Fin.isValue, one_ne_zero] at hL
  -- sort the outer norms
  set σ := Tuple.sort o with hσ
  have hmono : Monotone (o ∘ σ) := Tuple.monotone_sort o
  set z : Fin (k + 2) → ℝ := fun t => o (σ t) - 2.115246 with hz
  have hzsum : ∑ t, z t = ∑ t, o t - ((k : ℝ) + 2) * 2.115246 := by
    have hperm : ∑ t, o (σ t) = ∑ t, o t := Equiv.sum_comp σ o
    simp only [hz, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hperm];
        push_cast; ring
  set X := ∑ i, (s i - 2) with hX
  -- `X + 0.56 Σ_k y_k > d`
  have hLd : d < X + 0.56 * ∑ t, z t := by
    have e : ∑ i : Fin 23, (s i - 2) / d + ∑ t : Fin (k + 2), (o t - 2.115246) / (d / 0.56) =
        (X + 0.56 * ∑ t, z t) / d := by
      rw [hzsum, ← sum_div, ← sum_div, hX]
      rw [sum_sub_distrib (f := o), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp; push_cast; ring
    have : 1 < (X + 0.56 * ∑ t, z t) / d := by rw [← e]; exact hL
    rwa [one_lt_div hd] at this
  -- the inequality of Lemma 6.6 for the inner points and the two least outer points
  have h2302 : 1 < X / 0.12162 + (z 0 + z 1 + 0.000492) / 0.159 := by
    set τ : Fin 2 → Fin (k + 2) := fun b => σ (Fin.castLE (by omega) b) with hτ
    set ι : Fin (23 + 2) → Fin (23 + (k + 2)) :=
      Fin.append (Fin.castAdd (k + 2)) (fun b : Fin 2 => Fin.natAdd 23 (τ b)) with hι
    have hιl : ∀ a : Fin 23, ι (Fin.castAdd 2 a) = Fin.castAdd (k + 2) a := fun a => by
      rw [hι]; exact Fin.append_left _ _ a
    have hιr : ∀ b : Fin 2, ι (Fin.natAdd 23 b) = Fin.natAdd 23 (τ b) := fun b => by
      rw [hι]; exact Fin.append_right _ _ b
    have hιinj : Function.Injective ι := by
      rw [hι, Fin.append_injective_iff]
      refine ⟨Fin.castAdd_injective _ _, fun a b hab => ?_, fun a b hab => ?_⟩
      · have := σ.injective ((Fin.natAdd_injective _ _) hab)
        exact Fin.castLE_injective _ this
      · have := congrArg Fin.val hab; simp at this; omega
    have hsepw : Sep 2 (y ∘ ι) := fun a b hab => hsep _ _ (fun h => hab (hιinj h))
    have L := (lem_2302 C2302 (y ∘ ι) hsepw (fun i hi => ?_) (fun i hi => ?_)).1
    · rw [sum_filter, sum_filter, Fin.sum_univ_add (a := 23) (b := 2),
        Fin.sum_univ_add (a := 23) (b := 2)] at L
      simp only [Function.comp_apply, hιl, hιr, Fin.val_castAdd, Fin.val_natAdd,
        Fin.is_lt, ↓reduceIte, add_lt_iff_neg_left, not_lt_zero, not_true_eq_false,
            not_false_eq_true,
        sum_const_zero, add_zero, zero_add, Fin.sum_univ_two] at L
      have e0 : z 0 = ‖y (Fin.natAdd 23 (τ 0))‖ - 2.115246 := rfl
      have e1 : z 1 = ‖y (Fin.natAdd 23 (τ 1))‖ - 2.115246 := rfl
      have hsd : (∑ i, (s i - 2)) / 0.12162 = ∑ i : Fin 23,
          (‖y (Fin.castAdd (k + 2) i)‖ - 2) / 0.12162 := by
        rw [sum_div]
      rw [e0, e1, hX, hsd]
      have key : (‖y (Fin.natAdd 23 (τ 0))‖ - 2.115246 +
          (‖y (Fin.natAdd 23 (τ 1))‖ - 2.115246) + 0.000492) / 0.159
          = (‖y (Fin.natAdd 23 (τ 0))‖ - 2.115) / 0.159 +
              (‖y (Fin.natAdd 23 (τ 1))‖ - 2.115) / 0.159 := by ring
      rw [key]; exact L
    · obtain ⟨a, rfl⟩ : ∃ a : Fin 23, i = Fin.castAdd 2 a := ⟨⟨i.val, hi⟩, by ext; simp⟩
      simp only [Function.comp_apply, hιl]
      have := hin (Fin.castAdd (k + 2) a) (by simp)
      exact ⟨this.1, by linarith [this.2]⟩
    · obtain ⟨b, rfl⟩ : ∃ b : Fin 2,
        i = Fin.natAdd 23 b := ⟨⟨i.val - 23, by omega⟩, by ext; simp; omega⟩
      simp only [Function.comp_apply, hιr]
      have h1 := hout (Fin.natAdd 23 (τ b)) (by simp)
      exact ⟨by linarith [h1.1], by linarith [h1.2, ζ_lt]⟩
  -- the band and the inner losses
  obtain ⟨j, hj, hj1, hj2, hinner⟩ := inner_loss (by norm_num) s hsin
  -- the point lies in the polytope
  have hP : ((X, z) : ℝ × (Fin (k + 2) → ℝ)) ∈ Poly23 k R d j := by
    refine ⟨hj1, hj2, fun t => ?_, fun t => ?_, fun t => ?_, h2302.le, hLd.le⟩
    · simp only [hz]; linarith [(hoout (σ t)).1]
    · have := hmono (Fin.castSucc_le_succ t); simp only [Function.comp_apply] at this;
        simp only [hz]; linarith
    · simp only [hz]; linarith [(hoout (σ t)).2]
  have hF : ((k : ℝ) + 2) * K1 2.115246 - 1 + η < F23 k j (X, z) := by
    by_cases hband : (j : ℝ) * (1 - K1 2.11525) ≤ ((k : ℝ) + 2) * K1 2.115246 - 1 + 0.1
    · exact concave_gt_of_extreme (poly23_compact k R d j) (F23_concave k R d j)
        (by unfold F23; have := K1_continuous; fun_prop) (CV.2 j (by omega) hband) _ hP
    · -- an omitted band: every term of `F23` past the first is nonnegative
      push Not at hband
      have hu1 : 2 ≤ 2 + (X - (j : ℝ) * 0.11525) := by linarith
      have hA := K1_le_one hu1
      have hB : ∀ t, 0 ≤ K1 2.115246 - K1 (2.115246 + z t) := fun t => by
        have hz0 : 0 ≤ z t := by simp only [hz]; linarith [(hoout (σ t)).1]
        have := K1_antitoneOn (show (2.115246 : ℝ) ∈ Set.Ici 2 by norm_num)
          (show 2.115246 + z t ∈ Set.Ici 2 by simp only [Set.mem_Ici]; linarith) (by linarith)
        linarith
      have hsumB := Finset.sum_nonneg (fun t (_ : t ∈ (Finset.univ : Finset (Fin (k + 2)))) => hB t)
      unfold F23
      simp only
      linarith [CV.1]
  -- `F23` at the point is at most the losses
  have hFle : F23 k j (X, z) ≤ ∑ i, (1 - K1 (s i)) + ∑ t, (K1 2.115246 - K1 (o t)) := by
    unfold F23
    have e : ∑ t, (K1 2.115246 - K1 (2.115246 + z t)) = ∑ t, (K1 2.115246 - K1 (o t)) := by
      simp only [hz, add_sub_cancel]
      exact Equiv.sum_comp σ (fun t => K1 2.115246 - K1 (o t))
    simp only at e ⊢
    rw [e]
    linarith
  have hsplit : ∑ i, K1 ‖y i‖ = ∑ i, K1 (s i) + ∑ t, K1 (o t) := Fin.sum_univ_add _
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, card_univ, card_univ,
      Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at hFle
  push_cast at hFle
  linarith

end D4Packing.CasePairs
