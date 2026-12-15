/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.ChordGen

/-!
# Proposition 6.2: the pair (27,24)

Proposition 6.2 (`prop_2724`): 24 inner and three outer points have `Σ K₁ < 24`, through Lemma 4.2
on ten pieces of the least outer norm: five with two classes, the least outer point joining the
inner points, four with three classes, and the last with the outer points as one class.
-/

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

/-- Three classes on 27 points: the first 24, the 25th, and the last two. -/
def cls3 : Fin 27 → Fin 3 := fun i => if i.val < 24 then 0 else if i.val < 25 then 1 else 2

theorem sum_cls3 (f : Fin 3 → ℝ) : ∑ i, f (cls3 i) = 24 * f 0 + f 1 + 2 * f 2 := by
  show ∑ i : Fin 27, f (if i.val < 24 then 0 else if i.val < 25 then 1 else 2) = _
  rw [Fin.sum_univ_eq_sum_range (fun j => f (if j < 24 then 0 else if j < 25 then 1 else 2)) 27]
  simp only [sum_range_succ, sum_range_zero]
  norm_num
  try ring

/-- The windows `[a, b]` of the least outer norm in the first five pieces. -/
noncomputable def win2724A : List (ℝ × ℝ) :=
  [(2.115246, 2.14), (2.14, 2.16), (2.16, 2.18), (2.18, 2.20), (2.20, 2.22)]

/-- The windows `[a, b]` of the least outer norm in the four pieces with three classes. -/
noncomputable def win2724B : List (ℝ × ℝ) :=
    [(2.22, 2.24), (2.24, 2.26), (2.26, 2.28), (2.28, 2.30)]

/-- The ten certificates of Proposition 6.2 exclude the systems of Lemma 4.2 with `σ = 0` and
`ū_r = min{1, A_r}`: in the first five windows `[a, b]`, class `0` the 24 inner points and the least
outer point with window `[2, b]`, class `1` the other two with window `[a, 2.572730]`; in the
windows from `2.22` to `2.30`, class `0` the 24 inner points with window `[2, 2.11525]`, class `1`
the least outer point with window `[a, b]`, class `2` the other two with window `[a, 2.572730]`; in
the last piece, class `0` the 24 inner points with window `[2, 2.11525]`, class `1` the three outer
points with window `[2.30, 2.572730]`. -/
def Check2724 : Prop :=
  (∀ p ∈ win2724A, ChordCheck (cls2 (n := 27) 25) (f2 2 p.1) (f2 p.2 2.572730) 0) ∧
  (∀ p ∈ win2724B, ChordCheck cls3 (f3 2 p.1 p.1) (f3 2.11525 p.2 2.572730) 0) ∧
  ChordCheck (cls2 (n := 27) 24) (f2 2 2.30) (f2 2.11525 2.572730) 0

section pieces

variable (y : Fin 27 → E4)

/-- The 25th point, the least outer point. -/
abbrev y24 : E4 := y ⟨24, by norm_num⟩

theorem pieceA (H : LemChord) (p : ℝ × ℝ) (hp1 : 2.115246 ≤ p.1) (hp12 : p.1 < p.2)
    (hp2 : p.2 ≤ 2.30)
    (hp2l : 2.11525 ≤ p.2)
    (C : ChordCheck (cls2 (n := 27) 25) (f2 2 p.1) (f2 p.2 2.572730) 0) (hsep : Sep 2 y)
    (hin : ∀ i : Fin 27, i.val < 24 → 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.11525)
    (hout : ∀ i : Fin 27, 24 ≤ i.val → ‖y24 y‖ ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.572730)
    (hf : p.1 ≤ ‖y24 y‖ ∧ ‖y24 y‖ ≤ p.2) : ∑ i, K1 ‖y i‖ < 24 := by
  have hK1a := K1_a1_bounds
  have hnorm : ∀ i, 2 ≤ ‖y i‖ := fun i => by
    by_cases h : i.val < 24
    · exact (hin i h).1
    · linarith [(hout i (by omega)).1, hf.1]
  have hTe : chordT (cls2 (n := 27) 25) (f2 2 p.1) 0 = 1 + 2 * K1 p.1 := by
    unfold chordT; rw [sum_cls2 (by norm_num) (fun r => K1 (f2 2 p.1 r))]
    simp only [f2, Fin.isValue, ↓reduceIte, one_ne_zero, K1_two]; push_cast; ring
  have hr2 : ∀ r : Fin 2, 2 ≤ f2 2 p.1 r ∧ f2 p.2 2.572730 r ≤ 2.64 := by
    intro r; by_cases hr : r = 0 <;> simp only [f2, hr, if_true, if_false, ↓reduceIte] <;>
        constructor <;> linarith
  have hrK : ∀ r : Fin 2, K1 (f2 p.2 2.572730 r) < K1 (f2 2 p.1 r) := by
    intro r; by_cases hr : r = 0 <;> simp only [f2, hr, if_true, if_false, ↓reduceIte]
    · exact K1_lt_of_lt le_rfl (by linarith) (by linarith)
    · rw [K1_v1]; exact K1_pos (by linarith) (by linarith [ζ_bounds.1])
  have := close_gen H y (cls2 25) (f2 2 p.1) (f2 p.2 2.572730) 0 hnorm hsep ?_ (fun i => hr2 _)
      (fun i => hrK _)
    le_rfl ?_ 24 (by norm_num) (by norm_num) ?_ C
  · linarith
  · intro i
    by_cases h : i.val < 25
    · have hc : cls2 (n := 27) 25 i = 0 := by unfold cls2; rw [if_pos h]
      rw [hc]; simp only [f2, ↓reduceIte]
      by_cases h' : i.val < 24
      · have := hin i h'; constructor <;> linarith
      · have hi : i = ⟨24, by norm_num⟩ := Fin.ext (by simp; omega)
        rw [hi]; constructor <;> linarith [hf.1, hf.2]
    · have hc : cls2 (n := 27) 25 i = 1 := by unfold cls2; rw [if_neg h]
      rw [hc]; simp only [f2, Fin.isValue, one_ne_zero, ↓reduceIte]
      have := hout i (by omega); constructor <;> linarith [hf.1]
  · rw [hTe]; linarith [K1_nonneg p.1]
  · intro i hi
    have hc : cls2 (n := 27) 25 i = 0 := by unfold cls2; rw [if_pos (by omega)]
    rw [hc, hTe]; simp only [f2, ↓reduceIte]; rw [K1_two]
    have h1 := K1_anti (by norm_num : (2 : ℝ) ≤ 2.115246) (show 2.115246 ≤ p.2 by linarith)
    have h2 := K1_le_one (show (2 : ℝ) ≤ p.1 by linarith)
    push_cast; linarith

theorem pieceB (H : LemChord) (p : ℝ × ℝ) (hp1 : 2.115246 ≤ p.1) (hp12 : p.1 < p.2)
    (hp2 : p.2 ≤ 2.30)
    (C : ChordCheck cls3 (f3 2 p.1 p.1) (f3 2.11525 p.2 2.572730) 0) (hsep : Sep 2 y)
    (hin : ∀ i : Fin 27, i.val < 24 → 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.11525)
    (hout : ∀ i : Fin 27, 24 ≤ i.val → ‖y24 y‖ ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.572730)
    (hf : p.1 ≤ ‖y24 y‖ ∧ ‖y24 y‖ ≤ p.2) : ∑ i, K1 ‖y i‖ < 24 := by
  have hK1v := K1_v0_bounds
  have hnorm : ∀ i, 2 ≤ ‖y i‖ := fun i => by
    by_cases h : i.val < 24
    · exact (hin i h).1
    · linarith [(hout i (by omega)).1, hf.1]
  have hpos : 0 < K1 p.1 := K1_pos (by linarith) (by linarith [ζ_bounds.1])
  have hTe : chordT cls3 (f3 2 p.1 p.1) 0 = 3 * K1 p.1 := by
    unfold chordT; rw [sum_cls3 (fun r => K1 (f3 2 p.1 p.1 r))]
    simp only [f3, Fin.isValue, ↓reduceIte, one_ne_zero, K1_two, Fin.reduceEq]; ring
  have hr2 : ∀ r : Fin 3, 2 ≤ f3 2 p.1 p.1 r ∧ f3 2.11525 p.2 2.572730 r ≤ 2.64 := by
    intro r; fin_cases r <;> simp only [f3, Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
        one_ne_zero,
      Fin.reduceFinMk, Fin.reduceEq] <;> constructor <;> linarith
  have hrK : ∀ r : Fin 3, K1 (f3 2.11525 p.2 2.572730 r) < K1 (f3 2 p.1 p.1 r) := by
    intro r; fin_cases r <;> simp only [f3, Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
        one_ne_zero,
      Fin.reduceFinMk, Fin.reduceEq]
    · exact K1_lt_of_lt le_rfl (by norm_num) (by norm_num)
    · exact K1_lt_of_lt (by linarith) hp12 (by linarith)
    · rw [K1_v1]; exact hpos
  have := close_gen H y cls3 (f3 2 p.1 p.1) (f3 2.11525 p.2 2.572730) 0 hnorm hsep ?_
      (fun i => hr2 _)
    (fun i => hrK _) le_rfl ?_ 24 (by norm_num) (by norm_num) ?_ C
  · linarith
  · intro i
    by_cases h : i.val < 24
    · have hc : cls3 i = 0 := by unfold cls3; rw [if_pos h]
      rw [hc]; simp only [f3, ↓reduceIte]; exact hin i h
    · by_cases h' : i.val < 25
      · have hc : cls3 i = 1 := by unfold cls3; rw [if_neg h, if_pos h']
        have hi : i = ⟨24, by norm_num⟩ := Fin.ext (by simp; omega)
        rw [hc]; simp only [f3, Fin.isValue, one_ne_zero, ↓reduceIte]; rw [hi]; exact hf
      · have hc : cls3 i = 2 := by unfold cls3; rw [if_neg h, if_neg h']
        rw [hc]; simp only [f3, Fin.isValue, ↓reduceIte, Fin.reduceEq]
        have := hout i (by omega); constructor <;> linarith [hf.1]
  · rw [hTe]; linarith
  · intro i hi
    have hc : cls3 i = 0 := by unfold cls3; rw [if_pos hi]
    rw [hc, hTe]; simp only [f3, ↓reduceIte]; rw [K1_two]
    have h2 := K1_le_one (show (2 : ℝ) ≤ p.1 by linarith)
    push_cast; linarith

theorem pieceC (H : LemChord) (C : ChordCheck (cls2 (n := 27) 24) (f2 2 2.30)
    (f2 2.11525 2.572730) 0)
    (hsep : Sep 2 y)
    (hin : ∀ i : Fin 27, i.val < 24 → 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.11525)
    (hout : ∀ i : Fin 27, 24 ≤ i.val → ‖y24 y‖ ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.572730)
    (hf : 2.30 ≤ ‖y24 y‖) : ∑ i, K1 ‖y i‖ < 24 := by
  have hK1v := K1_v0_bounds
  have hnorm : ∀ i, 2 ≤ ‖y i‖ := fun i => by
    by_cases h : i.val < 24
    · exact (hin i h).1
    · linarith [(hout i (by omega)).1]
  have hpos : 0 < K1 2.30 := K1_pos (by norm_num) (by linarith [ζ_bounds.1])
  have hTe : chordT (cls2 (n := 27) 24) (f2 2 2.30) 0 = 3 * K1 2.30 := by
    unfold chordT; rw [sum_cls2 (by norm_num) (fun r => K1 (f2 2 2.30 r))]
    simp only [f2, Fin.isValue, ↓reduceIte, one_ne_zero, K1_two]; (push_cast; norm_num) <;> ring
  have hr2 : ∀ r : Fin 2, 2 ≤ f2 2 2.30 r ∧ f2 2.11525 2.572730 r ≤ 2.64 := by
    intro r; by_cases hr : r = 0 <;> simp only [f2, hr, if_true, if_false, ↓reduceIte] <;> norm_num
  have hrK : ∀ r : Fin 2, K1 (f2 2.11525 2.572730 r) < K1 (f2 2 2.30 r) := by
    intro r; by_cases hr : r = 0 <;> simp only [f2, hr, if_true, if_false, ↓reduceIte]
    · exact K1_lt_of_lt le_rfl (by norm_num) (by norm_num)
    · rw [K1_v1]; exact hpos
  have := close_gen H y (cls2 24) (f2 2 2.30) (f2 2.11525 2.572730) 0 hnorm hsep ?_ (fun i => hr2 _)
    (fun i => hrK _) le_rfl ?_ 24 (by norm_num) (by norm_num) ?_ C
  · linarith
  · intro i
    by_cases h : i.val < 24
    · have hc : cls2 (n := 27) 24 i = 0 := by unfold cls2; rw [if_pos h]
      rw [hc]; simp only [f2, ↓reduceIte]; exact hin i h
    · have hc : cls2 (n := 27) 24 i = 1 := by unfold cls2; rw [if_neg h]
      rw [hc]; simp only [f2, Fin.isValue, one_ne_zero, ↓reduceIte]
      have := hout i (by omega); constructor <;> linarith
  · rw [hTe]; linarith
  · intro i hi
    have hc : cls2 (n := 27) 24 i = 0 := by unfold cls2; rw [if_pos hi]
    rw [hc, hTe]; simp only [f2, ↓reduceIte]; rw [K1_two]
    have h2 := K1_le_one (show (2 : ℝ) ≤ 2.30 by norm_num)
    push_cast; linarith

end pieces

/-- Proposition 6.2 when the 25th point is the least outer point. -/
theorem prop_2724_sorted (H : LemChord) (C : Check2724) (y : Fin 27 → E4) (hsep : Sep 2 y)
    (hin : ∀ i : Fin 27, i.val < 24 → 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.11525)
    (hout : ∀ i : Fin 27, 24 ≤ i.val → 2.115246 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.572730)
    (hmin : ∀ i : Fin 27, 24 ≤ i.val → ‖y24 y‖ ≤ ‖y i‖) : ∑ i, K1 ‖y i‖ < 24 := by
  have hout' : ∀ i : Fin 27, 24 ≤ i.val → ‖y24 y‖ ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.572730 := fun i hi =>
    ⟨hmin i hi, (hout i hi).2⟩
  have hf := hout ⟨24, by norm_num⟩ le_rfl
  obtain ⟨C1, C2, C3⟩ := C
  have A := fun (p : ℝ × ℝ) (hp : p ∈ win2724A) (hp1 : 2.115246 ≤ p.1) (hp12 : p.1 < p.2)
      (hp2 : p.2 ≤ 2.30)
    (hp2l : 2.11525 ≤ p.2) (h1 : p.1 ≤ ‖y24 y‖) (h2 : ‖y24 y‖ ≤ p.2) =>
    pieceA y H p hp1 hp12 hp2 hp2l (C1 p hp) hsep hin hout' ⟨h1, h2⟩
  have B := fun (p : ℝ × ℝ) (hp : p ∈ win2724B) (hp1 : 2.115246 ≤ p.1) (hp12 : p.1 < p.2)
      (hp2 : p.2 ≤ 2.30)
    (h1 : p.1 ≤ ‖y24 y‖) (h2 : ‖y24 y‖ ≤ p.2) =>
    pieceB y H p hp1 hp12 hp2 (C2 p hp) hsep hin hout' ⟨h1, h2⟩
  rcases le_or_gt ‖y24 y‖ 2.14 with c1 | c1
  · exact A (2.115246, 2.14) (by norm_num [win2724A]) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hf.1 c1
  rcases le_or_gt ‖y24 y‖ 2.16 with c2 | c2
  · exact A (2.14, 2.16) (by norm_num [win2724A]) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) c1.le c2
  rcases le_or_gt ‖y24 y‖ 2.18 with c3 | c3
  · exact A (2.16, 2.18) (by norm_num [win2724A]) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) c2.le c3
  rcases le_or_gt ‖y24 y‖ 2.20 with c4 | c4
  · exact A (2.18, 2.20) (by norm_num [win2724A]) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) c3.le c4
  rcases le_or_gt ‖y24 y‖ 2.22 with c5 | c5
  · exact A (2.20, 2.22) (by norm_num [win2724A]) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) c4.le c5
  rcases le_or_gt ‖y24 y‖ 2.24 with c6 | c6
  · exact B (2.22, 2.24) (by norm_num [win2724B]) (by norm_num) (by norm_num) (by norm_num) c5.le c6
  rcases le_or_gt ‖y24 y‖ 2.26 with c7 | c7
  · exact B (2.24, 2.26) (by norm_num [win2724B]) (by norm_num) (by norm_num) (by norm_num) c6.le c7
  rcases le_or_gt ‖y24 y‖ 2.28 with c8 | c8
  · exact B (2.26, 2.28) (by norm_num [win2724B]) (by norm_num) (by norm_num) (by norm_num) c7.le c8
  rcases le_or_gt ‖y24 y‖ 2.30 with c9 | c9
  · exact B (2.28, 2.30) (by norm_num [win2724B]) (by norm_num) (by norm_num) (by norm_num) c8.le c9
  exact pieceC y H C3 hsep hin hout' c9.le

/-- **Proposition 6.2.** Let 24 points of `ℝ⁴` have norms in `[2, 2.11525]` and three more have
norms in `[2.115246, 2.572730]`, all at mutual distances at least `2`. Then `Σ K₁ < 24`. (From Lemma
4.2 and `Check2724`; the first 24 points are those of the first kind.) -/
theorem prop_2724 (H : LemChord) (C : Check2724) (y : Fin 27 → E4) (hsep : Sep 2 y)
    (hin : ∀ i : Fin 27, i.val < 24 → 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.11525)
    (hout : ∀ i : Fin 27, 24 ≤ i.val → 2.115246 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.572730) : ∑ i,
        K1 ‖y i‖ < 24 := by
  obtain ⟨k, hk, hkmin⟩ := (univ.filter (fun i : Fin 27 => 24 ≤ i.val)).exists_min_image
      (fun i => ‖y i‖)
    ⟨⟨24, by norm_num⟩, by simp⟩
  simp only [mem_filter, mem_univ, true_and] at hk hkmin
  set e := Equiv.swap (⟨24, by norm_num⟩ : Fin 27) k with he_def
  have he : ∀ i : Fin 27, (i.val < 24 ↔ (e i).val < 24) := by
    intro i
    rcases eq_or_ne i ⟨24, by norm_num⟩ with h | h
    · subst h; rw [he_def, Equiv.swap_apply_left]; simp only [lt_self_iff_false, false_iff, not_lt];
        exact hk
    · rcases eq_or_ne i k with h' | h'
      · subst h'; rw [he_def, Equiv.swap_apply_right];
          simp only [lt_self_iff_false, iff_false, not_lt]; exact hk
      · rw [he_def, Equiv.swap_apply_of_ne_of_ne h h']
  have hsum : ∑ i, K1 ‖(y ∘ e) i‖ = ∑ i, K1 ‖y i‖ := Equiv.sum_comp e (fun i => K1 ‖y i‖)
  rw [← hsum]
  refine prop_2724_sorted H C (y ∘ e) (fun i j hij => hsep _ _ (fun h => hij (e.injective h)))
    (fun i hi => hin (e i) ((he i).1 hi))
        (fun i hi => hout (e i) (by have := (he i).not.1; omega)) ?_
  intro i hi
  have h24 : e ⟨24, by norm_num⟩ = k := by rw [he_def, Equiv.swap_apply_left]
  show ‖y (e ⟨24, by norm_num⟩)‖ ≤ ‖y (e i)‖
  rw [h24]; exact hkmin (e i) (by have := (he i).not.1; omega)

end D4Packing.CasePairs
