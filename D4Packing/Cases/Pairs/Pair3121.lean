/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.ClosedForG
import D4Packing.Cases.Pairs.K1Floors

/-!
# Lemma E.1 (c) and the pair (31,21)

The start of the ladder of 23 inner points (`start23`), Lemma E.1 (c) from its rungs
(`lemma_ladders_c`) and the pairs `(23 + m, 23)`, and the pair (31,21) from the radial bound of
Section E.5 (`pair_31_21`).
-/

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

/-! ### The start of the ladder of `N = 23` -/

/-- The start of the ladder of 23 inner points in the proof of Lemma E.1 (c): 23 inner and two outer
points have `24 − Σ K₁ > 0.097398`, by Lemma 6.6 with the chords of `K₁` over `[2, 2.11525]` and
`[2.115, 2.274]`. -/
theorem start23 (C : Check2302) : ∀ Y, InOut 23 2 Y → ∑ y ∈ Y, K1 ‖y‖ < 24 - 0.097398 := by
  intro Y hY
  obtain ⟨y, hsep, hin, hout, -, hsum⟩ := family_of_inout Y hY
  rw [hsum]
  have hρ1 := ρ_gt
  have hρ2 := ρ_lt
  have hζ := ζ_lt
  have L := (lem_2302 C y hsep (fun i hi => ⟨(hin i hi).1, by linarith [(hin i hi).2]⟩)
    (fun i hi => ⟨by linarith [(hout i hi).1], by linarith [(hout i hi).2]⟩)).1
  have hk0 : K1 2.115 = P 0.115 := by rw [K1_P (by norm_num) (by norm_num)]; norm_num
  have hk1 : K1 2.11525 = P 0.11525 := by rw [K1_P (by norm_num) (by norm_num)]; norm_num
  have hk2 : K1 2.274 = P 0.274 := by rw [K1_P (by norm_num) (by norm_num)]; norm_num
  set need : ℝ := 2 * K1 2.115 - 1 + 0.097398 with hneed
  have hpos : 0 < need := by rw [hneed, hk0]; unfold P; norm_num
  have hci : need ≤ 0.12162 * (1 - K1 2.11525) / 0.11525 := by
      rw [hneed, hk0, hk1]; unfold P; norm_num
  have hco : need < K1 2.115 - K1 2.274 := by rw [hneed, hk0, hk2]; unfold P; norm_num
  set u : Fin (23 + 2) → ℝ := fun i =>
      if i.val < 23 then (‖y i‖ - 2) / 0.12162 else (‖y i‖ - 2.115) / 0.159 with hu
  set l : Fin (23 + 2) → ℝ := fun i =>
      if i.val < 23 then 1 - K1 ‖y i‖ else K1 2.115 - K1 ‖y i‖ with hl
  have hU : 1 < ∑ i, u i := by rw [hu, sum_ite]; exact L
  have hl0 : ∀ i, 0 ≤ l i := by
    intro i
    simp only [hl]
    split_ifs with h
    · linarith [K1_le_one (hin i h).1]
    · linarith [K1_anti (by norm_num : (2 : ℝ) ≤ 2.115)
        (by linarith [(hout i (by omega)).1] : (2.115 : ℝ) ≤ ‖y i‖)]
  have hlsum : need < ∑ i, l i := by
    by_cases hbig : ∃ i : Fin (23 + 2), 23 ≤ i.val ∧ 2.274 < ‖y i‖
    · obtain ⟨i, hi, hs⟩ := hbig
      have h1 := single_le_sum (f := l) (fun j _ => hl0 j) (mem_univ i)
      have h2 : K1 2.115 - K1 2.274 ≤ l i := by
        simp only [hl, ite_eq_right (by omega : ¬ i.val < 23)]
        linarith [K1_anti (by norm_num : (2 : ℝ) ≤ 2.274) hs.le]
      linarith
    · push Not at hbig
      have hpt : ∀ i, need * u i ≤ l i := by
        intro i
        simp only [hu, hl]
        split_ifs with h
        · have hc := K1_chord (a := 2) (v := 2.11525) (s := ‖y i‖) (by norm_num) (by norm_num)
            (hin i h).1
            (by linarith [(hin i h).2])
          rw [K1_two] at hc
          have hu0 : 0 ≤ (‖y i‖ - 2) / 0.12162 :=
              div_nonneg (by linarith [(hin i h).1]) (by norm_num)
          have e : 1 - K1 ‖y i‖ ≥
              (‖y i‖ - 2) / 0.12162 * (0.12162 * (1 - K1 2.11525) / 0.11525) := by
            rw [ge_iff_le, show (‖y i‖ - 2) / 0.12162 * (0.12162 * (1 - K1 2.11525) / 0.11525) =
              (‖y i‖ - 2) * (1 - K1 2.11525) / 0.11525 by field_simp, div_le_iff₀ (by norm_num)]
            linarith
          nlinarith [mul_le_mul_of_nonneg_left hci hu0]
        · have hi : 23 ≤ i.val := by omega
          have hc := K1_chord (a := 2.115) (v := 2.274) (s := ‖y i‖) (by norm_num) (by norm_num)
            (by linarith [(hout i hi).1]) (hbig i hi)
          have hu0 : 0 ≤ (‖y i‖ - 2.115) / 0.159 :=
              div_nonneg (by linarith [(hout i hi).1]) (by norm_num)
          have e : K1 2.115 - K1 ‖y i‖ ≥ (‖y i‖ - 2.115) / 0.159 * (K1 2.115 - K1 2.274) := by
            rw [ge_iff_le, div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
            norm_num at hc ⊢
            linarith
          nlinarith [mul_le_mul_of_nonneg_left hco.le hu0]
      have h3 : need * ∑ i, u i ≤ ∑ i, l i := by rw [mul_sum]; exact sum_le_sum fun i _ => hpt i
      nlinarith
  have hsplit : ∑ i, K1 ‖y i‖ = ∑ i : Fin (23 + 2),
      (if i.val < 23 then (1 : ℝ) else K1 2.115) - ∑ i, l i := by
    rw [← sum_sub_distrib]; refine sum_congr rfl fun i _ => ?_; simp only [hl]; split_ifs <;> ring
  have hc23 : (univ.filter (fun i : Fin (23 + 2) => i.val < 23)).card = 23 := by decide
  have hc2 : (univ.filter (fun i : Fin (23 + 2) => ¬ i.val < 23)).card = 2 := by decide
  have hconst : ∑ i : Fin (23 + 2),
      (if i.val < 23 then (1 : ℝ) else K1 2.115) = 23 + 2 * K1 2.115 := by
    rw [sum_ite, sum_const, sum_const, hc23, hc2]; simp
  rw [hsplit, hconst]
  linarith

/-! ### The ladder of `N = 23` -/

/-- The rows `(m, R_m, η_m)` of Table 3 for 23 inner points. -/
noncomputable def rungs23 : List (ℕ × ℝ × ℝ) :=
  [(3, 2.455, 0.039), (4, 2.520, 0.0195), (5, 2.545, 0.0105), (6, 2.556, 0.0054),
      (7, 2.563, 0.0025),
   (8, 2.566, 0.00008)]

/-- The rungs of Lemma E.1 (c): for `m = 3, …, 8`, 23 inner and `m` outer points with all outer
norms at most `R_m` have `Σ K₁ < 24 − η_m` (proved from Lemma 6.3, the vertex comparison and one
certificate per rung in `Main.lean`). -/
def Rungs23 : Prop := ∀ r ∈ rungs23, RungBound 23 r.1 r.2.2 r.2.1

/-- **Lemma E.1 (c).** Let `Y` have `N` inner and `m` outer points, and let `R_m` and `η_m` be as in
Table 3. If `N = 23` and `3 ≤ m ≤ 8`, that is, in the pairs `(26,23)` to `(31,23)`, then
`Σ K₁ < 24 − η_m`. (From the certificate of Lemma 6.6 and `Rungs23`.) -/
theorem lemma_ladders_c (C : Check2302) (R : Rungs23) :
    ∀ p ∈ ([(3, 0.039), (4, 0.0195), (5, 0.0105), (6, 0.0054), (7, 0.0025),
        (8, 0.00008)] : List (ℕ × ℝ)),
      ∀ Y, InOut 23 p.1 Y → ∑ y ∈ Y, K1 ‖y‖ < 24 - p.2 := by
  have b2 := start23 C
  have r3 := R (3, 2.455, 0.039) (by simp [rungs23])
  have r4 := R (4, 2.520, 0.0195) (by simp [rungs23])
  have r5 := R (5, 2.545, 0.0105) (by simp [rungs23])
  have r6 := R (6, 2.556, 0.0054) (by simp [rungs23])
  have r7 := R (7, 2.563, 0.0025) (by simp [rungs23])
  have r8 := R (8, 2.566, 0.00008) (by simp [rungs23])
  have b3 := lem_removal 23 3 0.097398 0.039 2.455 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) b2 r3
    (by rw [K1_P (by norm_num) (by norm_num)]; unfold P; norm_num)
  have b4 := lem_removal 23 4 0.039 0.0195 2.520 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) b3 r4
    (by rw [K1_P (by norm_num) (by norm_num)]; unfold P; norm_num)
  have b5 := lem_removal 23 5 0.0195 0.0105 2.545 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) b4 r5
    (by rw [K1_P (by norm_num) (by norm_num)]; unfold P; norm_num)
  have b6 := lem_removal 23 6 0.0105 0.0054 2.556 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) b5 r6
    (by rw [K1_P (by norm_num) (by norm_num)]; unfold P; norm_num)
  have b7 := lem_removal 23 7 0.0054 0.0025 2.563 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) b6 r7
    (by rw [K1_P (by norm_num) (by norm_num)]; unfold P; norm_num)
  have b8 := lem_removal 23 8 0.0025 0.00008 2.566 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) b7 r8
    (by rw [K1_P (by norm_num) (by norm_num)]; unfold P; norm_num)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [b3, b4, b5, b6, b7, b8]

/-- The pairs `(23 + m, 23)`, `3 ≤ m ≤ 8`, by Lemma E.1 (c). -/
theorem pair_23 (C : Check2302) (R : Rungs23) (n : ℕ) (hn : n - 23 ∈ [3, 4, 5, 6, 7, 8])
    (_h23 : 23 ≤ n) :
    PairBound n 23 := by
  intro y hmono hnorm hsep hN
  obtain ⟨hio, hsum⟩ := inout_of_family y hnorm hsep hN
  rw [← hsum]
  have L := lemma_ladders_c C R
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with h | h | h | h | h | h <;> rw [h] at hio
  · have := L (3, 0.039) (by simp) _ hio; simp only at this; linarith
  · have := L (4, 0.0195) (by simp) _ hio; simp only at this; linarith
  · have := L (5, 0.0105) (by simp) _ hio; simp only at this; linarith
  · have := L (6, 0.0054) (by simp) _ hio; simp only at this; linarith
  · have := L (7, 0.0025) (by simp) _ hio; simp only at this; linarith
  · have := L (8, 0.00008) (by simp) _ hio; simp only at this; linarith

/-! ### The radial pairs -/

/-- The radial bound for `(31,21)` (Section E.5, from Proposition E.4): `31` points with
nondecreasing norms in `[2, ζ)`, mutual distances at least `2` and `21` inner, whose four largest
norms exceed `2.220`, `2.320`, `2.400` and `2.470`, have `Σ K₁ < 23.9999`. -/
def RadialCheck3121 : Prop :=
  ∀ y : Fin 31 → E4, Monotone (fun i => ‖y i‖) → (∀ i, 2 ≤ ‖y i‖ ∧ ‖y i‖ < ζ) → Sep 2 y →
    (univ.filter (fun i => ‖y i‖ ≤ ρ)).card = 21 →
    2.220 < ‖y ⟨27, by norm_num⟩‖ → 2.320 < ‖y ⟨28, by norm_num⟩‖ → 2.400 < ‖y ⟨29, by norm_num⟩‖ →
    2.470 < ‖y ⟨30, by norm_num⟩‖ → ∑ i, K1 ‖y i‖ < 23.9999

/-- The pair (31,21), from Proposition 3.5 (through Lemma 3.6) and `RadialCheck3121`. -/
theorem pair_31_21 (H : PropNear) (C : RadialCheck3121) : PairBound 31 21 := by
  intro y hmono hnorm hsep hN
  by_contra hc
  push Not at hc
  have L := lem_K1floors (y := y) H (by norm_num) (by norm_num) hmono (fun i => (hnorm i).1) hsep
      (by linarith)
  have h28 : 2.220 < ‖y ⟨27, by norm_num⟩‖ :=
    lt_of_le_of_lt (by norm_num [Rf]) (L 28 (by norm_num) (by norm_num))
  have h29 : 2.320 < ‖y ⟨28, by norm_num⟩‖ :=
    lt_of_le_of_lt (by norm_num [Rf]) (L 29 (by norm_num) (by norm_num))
  have h30 : 2.400 < ‖y ⟨29, by norm_num⟩‖ :=
    lt_of_le_of_lt (by norm_num [Rf]) (L 30 (by norm_num) (by norm_num))
  have h31 : 2.470 < ‖y ⟨30, by norm_num⟩‖ :=
    lt_of_le_of_lt (by norm_num [Rf]) (L 31 (by norm_num) (by norm_num))
  have := C y hmono hnorm hsep hN h28 h29 h30 h31
  linarith

end D4Packing.CasePairs
