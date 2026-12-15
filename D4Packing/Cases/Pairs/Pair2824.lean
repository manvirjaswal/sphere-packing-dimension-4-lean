/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.Assembly

/-!
# The pair (28,24) in six pieces (Section 6.1)

The pair `(28,24)` of Table 1, split into six pieces by the least outer norm `f₁` at `2.16`, `2.19`,
`2.22`, `2.235` and `2.25`, each closed through Lemma 4.2 by a certificate (`pair_28_24`).
-/

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

section gen

variable {n : ℕ} (y : Fin n → E4)

/-- A piece with `f₁ ∈ [a, b]`: class `0` is the 24 inner points and the outer point of norm `f₁`,
with window `[2, b]`, and class `1` the other `n − 25` points, with window `[a, 2.572730]`. -/
theorem pieceA_gen (H : LemChord) (hn : 25 < n) (hn32 : n ≤ 32) (p : ℝ × ℝ) (hp1 : 2.115246 ≤ p.1)
    (hp12 : p.1 < p.2) (hp2 : p.2 ≤ 2.30) (hp2l : 2.11525 ≤ p.2)
    (C : ChordCheck (cls2 (n := n) 25) (f2 2 p.1) (f2 p.2 2.572730) 0) (hsep : Sep 2 y)
    (hin : ∀ i : Fin n, i.val < 24 → 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.11525)
    (hout : ∀ i : Fin n, 24 ≤ i.val → ‖y ⟨24, by omega⟩‖ ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.572730)
    (hf : p.1 ≤ ‖y ⟨24, by omega⟩‖ ∧ ‖y ⟨24, by omega⟩‖ ≤ p.2) : ∑ i, K1 ‖y i‖ < 24 := by
  have hK1a := K1_a1_bounds
  have hnorm : ∀ i, 2 ≤ ‖y i‖ := fun i => by
    by_cases h : i.val < 24
    · exact (hin i h).1
    · linarith [(hout i (by omega)).1, hf.1]
  have hTe : chordT (cls2 (n := n) 25) (f2 2 p.1) 0 = 1 + ((n - 25 : ℕ) : ℝ) * K1 p.1 := by
    unfold chordT; rw [sum_cls2 (by omega) (fun r => K1 (f2 2 p.1 r))]
    simp only [f2, Fin.isValue, ↓reduceIte, one_ne_zero, K1_two]; push_cast; ring
  have hm0 : (0 : ℝ) ≤ ((n - 25 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm7 : ((n - 25 : ℕ) : ℝ) ≤ 7 := by exact_mod_cast (show n - 25 ≤ 7 by omega)
  have hr2 : ∀ r : Fin 2, 2 ≤ f2 2 p.1 r ∧ f2 p.2 2.572730 r ≤ 2.64 := by
    intro r; by_cases hr : r = 0 <;> simp only [f2, hr, if_true, if_false, ↓reduceIte] <;>
        constructor <;> linarith
  have hrK : ∀ r : Fin 2, K1 (f2 p.2 2.572730 r) < K1 (f2 2 p.1 r) := by
    intro r; by_cases hr : r = 0 <;> simp only [f2, hr, if_true, if_false, ↓reduceIte]
    · exact K1_lt_of_lt le_rfl (by linarith) (by linarith)
    · rw [K1_v1]; exact K1_pos (by linarith) (by linarith [ζ_bounds.1])
  have := close_gen H y (cls2 25) (f2 2 p.1) (f2 p.2 2.572730) 0 hnorm hsep ?_ (fun i => hr2 _)
      (fun i => hrK _)
    le_rfl ?_ 24 (by norm_num) (by omega) ?_ C
  · linarith
  · intro i
    by_cases h : i.val < 25
    · have hc : cls2 (n := n) 25 i = 0 := by unfold cls2; rw [if_pos h]
      rw [hc]; simp only [f2, ↓reduceIte]
      by_cases h' : i.val < 24
      · have := hin i h'; constructor <;> linarith
      · have hi : i = ⟨24, by omega⟩ := Fin.ext (by simp; omega)
        rw [hi]; constructor <;> linarith [hf.1, hf.2]
    · have hc : cls2 (n := n) 25 i = 1 := by unfold cls2; rw [if_neg h]
      rw [hc]; simp only [f2, Fin.isValue, one_ne_zero, ↓reduceIte]
      have := hout i (by omega); constructor <;> linarith [hf.1]
  · rw [hTe]; have := K1_nonneg p.1; nlinarith
  · intro i hi
    have hc : cls2 (n := n) 25 i = 0 := by unfold cls2; rw [if_pos (by omega)]
    rw [hc, hTe]; simp only [f2, ↓reduceIte]; rw [K1_two]
    have h1 := K1_anti (by norm_num : (2 : ℝ) ≤ 2.115246) (show 2.115246 ≤ p.2 by linarith)
    have h2 := K1_le_one (show (2 : ℝ) ≤ p.1 by linarith)
    have h3 := K1_nonneg p.1
    push_cast; nlinarith

/-- A piece with `f₁ ≥ a`: class `0` is the 24 inner points, with window `[2, 2.11525]`, and class
`1` the `n − 24` outer points, with window `[a, 2.572730]`. -/
theorem pieceC_gen (H : LemChord) (hn : 24 < n) (hn32 : n ≤ 32) (a : ℝ) (ha1 : 2.115246 ≤ a)
    (ha2 : a ≤ 2.5)
    (C : ChordCheck (cls2 (n := n) 24) (f2 2 a) (f2 2.11525 2.572730) 0) (hsep : Sep 2 y)
    (hin : ∀ i : Fin n, i.val < 24 → 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.11525)
    (hout : ∀ i : Fin n, 24 ≤ i.val → a ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.572730) : ∑ i, K1 ‖y i‖ < 24 := by
  have hK1v := K1_v0_bounds
  have hnorm : ∀ i, 2 ≤ ‖y i‖ := fun i => by
    by_cases h : i.val < 24
    · exact (hin i h).1
    · linarith [(hout i (by omega)).1]
  have hpos : 0 < K1 a := K1_pos (by linarith) (by linarith [ζ_bounds.1])
  have hle1 : K1 a ≤ 1 := K1_le_one (by linarith)
  have hTe : chordT (cls2 (n := n) 24) (f2 2 a) 0 = ((n - 24 : ℕ) : ℝ) * K1 a := by
    unfold chordT; rw [sum_cls2 (by omega) (fun r => K1 (f2 2 a r))]
    simp only [f2, Fin.isValue, ↓reduceIte, one_ne_zero, K1_two]; push_cast; ring
  have hm1 : (1 : ℝ) ≤ ((n - 24 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - 24 by omega)
  have hm8 : ((n - 24 : ℕ) : ℝ) ≤ 8 := by exact_mod_cast (show n - 24 ≤ 8 by omega)
  have hr2 : ∀ r : Fin 2, 2 ≤ f2 2 a r ∧ f2 2.11525 2.572730 r ≤ 2.64 := by
    intro r; by_cases hr : r = 0 <;> simp only [f2, hr, if_true, if_false, ↓reduceIte] <;>
        constructor <;> linarith
  have hrK : ∀ r : Fin 2, K1 (f2 2.11525 2.572730 r) < K1 (f2 2 a r) := by
    intro r; by_cases hr : r = 0 <;> simp only [f2, hr, if_true, if_false, ↓reduceIte]
    · exact K1_lt_of_lt le_rfl (by norm_num) (by norm_num)
    · rw [K1_v1]; exact hpos
  have := close_gen H y (cls2 24) (f2 2 a) (f2 2.11525 2.572730) 0 hnorm hsep ?_ (fun i => hr2 _)
    (fun i => hrK _) le_rfl ?_ 24 (by norm_num) (by omega) ?_ C
  · linarith
  · intro i
    by_cases h : i.val < 24
    · have hc : cls2 (n := n) 24 i = 0 := by unfold cls2; rw [if_pos h]
      rw [hc]; simp only [f2, ↓reduceIte]; exact hin i h
    · have hc : cls2 (n := n) 24 i = 1 := by unfold cls2; rw [if_neg h]
      rw [hc]; simp only [f2, Fin.isValue, one_ne_zero, ↓reduceIte]
      exact hout i (by omega)
  · rw [hTe]; nlinarith
  · intro i hi
    have hc : cls2 (n := n) 24 i = 0 := by unfold cls2; rw [if_pos hi]
    rw [hc, hTe]; simp only [f2, ↓reduceIte]; rw [K1_two]
    push_cast; nlinarith

end gen

/-- The windows `[a, b]` of the least outer norm in the first five pieces of `(28,24)`. -/
noncomputable def win2824 : List (ℝ × ℝ) :=
  [(2.115246, 2.16), (2.16, 2.19), (2.19, 2.22), (2.22, 2.235), (2.235, 2.25)]

/-- The six certificates of `(28,24)` exclude the systems of Lemma 4.2 with `σ = 0` and
`ū_r = min{1, A_r}`: in the first five pieces (`f₁ ∈ [a, b]`), class `0` the 24 inner points and the
least outer point with window `[2, b]`, class `1` the other three with window `[a, 2.572730]`; in
the last piece (`f₁ ≥ 2.25`), class `0` the 24 inner points with window `[2, 2.11525]`, class `1`
the four outer points with window `[2.25, 2.572730]`. -/
def Check2824 : Prop :=
  (∀ p ∈ win2824, ChordCheck (cls2 (n := 28) 25) (f2 2 p.1) (f2 p.2 2.572730) 0) ∧
  ChordCheck (cls2 (n := 28) 24) (f2 2 2.25) (f2 2.11525 2.572730) 0

/-- The pair (28,24) in six pieces, from Lemma 4.2 and the six certificates. -/
theorem pair_28_24 (H : LemChord) (C : Check2824) : PairBound 28 24 := by
  intro y hmono hnorm hsep hN
  obtain ⟨hin, hout0⟩ := windows_of_sorted y hmono 24 hN hnorm
  have hle : ∀ i j : Fin 28, i.val ≤ j.val → ‖y i‖ ≤ ‖y j‖ := fun i j h =>
      hmono (Fin.mk_le_mk.mpr h)
  have hout : ∀ i : Fin 28, 24 ≤ i.val → ‖y ⟨24, by norm_num⟩‖ ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.572730 :=
      fun i hi =>
    ⟨hle _ _ hi, (hout0 i hi).2⟩
  have hf := hout0 ⟨24, by norm_num⟩ le_rfl
  obtain ⟨C1, C2⟩ := C
  have A := fun (p : ℝ × ℝ) (hp : p ∈ win2824) (hp1 : 2.115246 ≤ p.1) (hp12 : p.1 < p.2)
      (hp2 : p.2 ≤ 2.30)
    (hp2l : 2.11525 ≤ p.2) (h1 : p.1 ≤ ‖y ⟨24, by norm_num⟩‖) (h2 : ‖y ⟨24, by norm_num⟩‖ ≤ p.2) =>
    pieceA_gen y H (by norm_num) (by norm_num) p hp1 hp12 hp2 hp2l (C1 p hp) hsep hin hout ⟨h1, h2⟩
  rcases le_or_gt ‖y ⟨24, by norm_num⟩‖ 2.16 with c1 | c1
  · exact A (2.115246, 2.16) (by norm_num [win2824]) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hf.1 c1
  rcases le_or_gt ‖y ⟨24, by norm_num⟩‖ 2.19 with c2 | c2
  · exact A (2.16, 2.19) (by norm_num [win2824]) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) c1.le c2
  rcases le_or_gt ‖y ⟨24, by norm_num⟩‖ 2.22 with c3 | c3
  · exact A (2.19, 2.22) (by norm_num [win2824]) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) c2.le c3
  rcases le_or_gt ‖y ⟨24, by norm_num⟩‖ 2.235 with c4 | c4
  · exact A (2.22, 2.235) (by norm_num [win2824]) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) c3.le c4
  rcases le_or_gt ‖y ⟨24, by norm_num⟩‖ 2.25 with c5 | c5
  · exact A (2.235, 2.25) (by norm_num [win2824]) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) c4.le c5
  have := pieceC_gen y H (by norm_num) (by norm_num) 2.25 (by norm_num) (by norm_num) C2 hsep hin
    (fun i hi => ⟨by linarith [(hout i hi).1], (hout i hi).2⟩)
  linarith

end D4Packing.CasePairs
