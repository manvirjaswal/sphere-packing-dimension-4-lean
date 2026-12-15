/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cases.Pairs.TwentyFive
import D4Packing.Cases.Pairs.Pair2725
import D4Packing.Cases.Pairs.Pair2724
import D4Packing.Cases.Pairs.Ladders

/-!
# Theorem 6.12 from one closing per pair

Theorem 6.12 (`ThmCases`) from the bound `PairBound n N` for each of the 51 pairs of Theorem 3.1
(`thm_cases_of_pairs`), with the closings of Table 1 for the pairs with 25 points (Proposition
6.10), for `(27,25)` (Proposition 6.1), `(27,24)` (Proposition 6.2), the ladder of 21 inner points
(Lemma E.1 (a)) and the ordinary pairs of Section 6.1; the other pairs enter as hypotheses
(`thm_cases_assembly`).
-/

namespace D4Packing.CasePairs

open D4Packing.PackingBounds Real Finset D4Packing.Cases

/-- The bound of Theorem 6.12 for one pair `(n, N)`. -/
def PairBound (n N : ℕ) : Prop :=
  ∀ y : Fin n → E4, Monotone (fun i => ‖y i‖) → (∀ i, 2 ≤ ‖y i‖ ∧ ‖y i‖ < ζ) → Sep 2 y →
    (univ.filter (fun i => ‖y i‖ ≤ ρ)).card = N → ∑ i, K1 ‖y i‖ < 24

/-- Theorem 6.12 from the bound for each of its 51 pairs. -/
theorem thm_cases_of_pairs (h : ∀ n N, inTable n N → PairBound n N) : ThmCases :=
  fun n N hT y hm hn hs hN => h n N hT y hm hn hs hN

/-- With nondecreasing norms and `N` inner points, the first `N` points lie in `[2, 2.11525]` and
the others in `[2.115246, 2.572730]` (the setting of Section 6). -/
theorem windows_of_sorted {n : ℕ} (y : Fin n → E4) (hmono : Monotone (fun i => ‖y i‖)) (N : ℕ)
    (hN : (univ.filter (fun i => ‖y i‖ ≤ ρ)).card = N) (hnorm : ∀ i, 2 ≤ ‖y i‖ ∧ ‖y i‖ < ζ) :
    (∀ i : Fin n, i.val < N → 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.11525) ∧
      (∀ i : Fin n, N ≤ i.val → 2.115246 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 2.572730) := by
  constructor
  · intro i hi
    have := in_std_windows y hmono N hN hnorm i
    have hc : cls2 (n := n) N i = 0 := by unfold cls2; rw [if_pos hi]
    rw [hc] at this; simpa [aStd, vStd] using this
  · intro i hi
    have := in_std_windows y hmono N hN hnorm i
    have hc : cls2 (n := n) N i = 1 := by unfold cls2; rw [if_neg (by omega)]
    rw [hc] at this; simpa [aStd, vStd] using this

/-- Proposition 6.10, as the bound for the pairs `(25, N)`. -/
theorem pair_25 (N : ℕ) (hmixed : PropMixed) (hstab : LemStabpoleRestricted) (C2302 : Check2302)
    (C241 : Check241)
    (CA : CheckA) (C25i : Check25i) : PairBound 25 N := by
  intro y hmono hnorm hsep _
  have := prop_25 hmixed hstab C2302 C241 CA C25i y hmono hnorm hsep
  linarith

/-- The certificate of an ordinary pair of Section 6.1 excludes the system of Lemma 4.2 with
`σ = 0`, `ū_r = min{1, A_r}`, the `N` inner points in `[2, 2.11525]` as class `0` and the `n − N`
outer points in `[2.115246, 2.572730]` as class `1`. -/
def StdCheck (n N : ℕ) : Prop := ¬ ChordSolvable (cls2 (n := n) N) aStd vStd (hStd N (n - N) 0) 0

theorem Tstd_pos (N m : ℕ) (h : 0 < (N : ℝ) + m * 0.62798 - 24) : 0 < Tstd N m 0 := by
  have := (Tstd_bounds N m 0).1; linarith

/-- An ordinary pair of Section 6.1, from Lemma 4.2 and its certificate. -/
theorem pair_std (H : LemChord) (n N : ℕ) (hN1 : 1 ≤ N) (hNn : N < n) (hNle : N ≤ 32)
    (hT : 0 < Tstd N (n - N) 0) (C : StdCheck n N) : PairBound n N := by
  intro y hmono hnorm hsep hN
  have := std_close H N hN1 hNn 0 le_rfl zero_le_one hT y hmono hnorm hsep hN hNle C
  linarith

/-- Proposition 6.1, as the bound for the pair `(27,25)`. -/
theorem pair_27_25 (H : LemChord) (C : Check2725) : PairBound 27 25 := by
  intro y hmono hnorm hsep hN
  obtain ⟨hin, hout⟩ := windows_of_sorted y hmono 25 hN hnorm
  exact prop_2725 H C y hsep hin hout

/-- Proposition 6.2, as the bound for the pair `(27,24)`. -/
theorem pair_27_24 (H : LemChord) (C : Check2724) : PairBound 27 24 := by
  intro y hmono hnorm hsep hN
  obtain ⟨hin, hout⟩ := windows_of_sorted y hmono 24 hN hnorm
  exact prop_2724 H C y hsep hin hout

/-- Lemma E.1 (a), as the bound for the pairs `(21 + m, 21)` with `5 ≤ m ≤ 9`. -/
theorem pair_ladder21 (H : LemChord) (C : CheckLadder21) (n : ℕ) (hn : n - 21 ∈ [5, 6, 7, 8, 9])
    (h21 : 21 ≤ n) : PairBound n 21 := by
  intro y hmono hnorm hsep hN
  obtain ⟨hio, hsum⟩ := inout_of_family y hnorm hsep hN
  have key : ∃ η : ℝ, 0 ≤ η ∧
      (n - 21, η) ∈ ([(5, 0.22314), (6, 0.1416), (7, 0.08042), (8, 0.03345), (9, 0.00008)] : List
          (ℕ × ℝ)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with h | h | h | h | h <;> rw [h]
    · exact ⟨0.22314, by norm_num, by simp⟩
    · exact ⟨0.1416, by norm_num, by simp⟩
    · exact ⟨0.08042, by norm_num, by simp⟩
    · exact ⟨0.03345, by norm_num, by simp⟩
    · exact ⟨0.00008, by norm_num, by simp⟩
  obtain ⟨η, hη, hp⟩ := key
  have := lemma_ladders_a H C _ hp _ hio
  rw [← hsum]; linarith

/-- The 23 ordinary pairs of Section 6.1 closed by `StdCheck`: `(28,25)`–`(31,25)`,
`(29,24)`–`(31,24)`, `(26,25)`, `(27,26)`, `(28,26)`–`(31,26)`, `(28,27)`–`(31,27)` and
`(32,22)`–`(32,27)`. -/
def stdPairs : List (ℕ × ℕ) :=
  [(28, 25), (29, 25), (30, 25), (31, 25), (29, 24), (30, 24), (31, 24),
   (26, 25), (27, 26), (28, 26), (29, 26), (30, 26), (31, 26), (28, 27), (29, 27), (30, 27),
       (31, 27),
   (32, 22), (32, 23), (32, 24), (32, 25), (32, 26), (32, 27)]

/-- The 18 pairs closed in other files: 22 and 23 inner points (Sections E.1 and E.4), `(26,24)`,
`(28,24)`, `(27,20)` and `(28,20)` (closed for `G`), `(29,20)` and `(31,21)` (the radial bound). -/
def restPairs : List (ℕ × ℕ) :=
  [(26, 22), (27, 22), (28, 22), (29, 22), (30, 22), (31, 22),
   (26, 23), (27, 23), (28, 23), (29, 23), (30, 23), (31, 23),
   (26, 24), (28, 24), (27, 20), (28, 20), (29, 20), (31, 21)]

/-- Theorem 6.12 from Lemma 4.2 (`LemChord`), Proposition 3.7 (`PropMixed`), Lemma 5.8 restricted
(`LemStabpoleRestricted`), the certificates of Lemma 6.6, of the 39 slices of Table 2, of
Propositions 6.10, 6.1 and 6.2, of Lemma E.1 (a) and of the 23 ordinary pairs, and the bounds for
the 18 pairs of `restPairs`. -/
theorem thm_cases_assembly (H : LemChord) (hmixed : PropMixed) (hstab : LemStabpoleRestricted)
    (C2302 : Check2302) (C241 : Check241) (CA : CheckA) (C25i : Check25i) (C2725 : Check2725)
    (C2724 : Check2724) (CL21 : CheckLadder21) (Cstd : ∀ n N, (n, N) ∈ stdPairs → StdCheck n N)
    (Prest : ∀ n N, (n, N) ∈ restPairs → PairBound n N) : ThmCases := by
  apply thm_cases_of_pairs
  intro n N hT
  unfold inTable at hT
  rcases hT with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ |
      ⟨rfl, h1, h2⟩ |
    ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ <;> interval_cases N
  all_goals first
    | exact pair_25 _ hmixed hstab C2302 C241 CA C25i
    | exact Prest _ _ (by decide)
    | exact pair_27_25 H C2725
    | exact pair_27_24 H C2724
    | exact pair_ladder21 H CL21 _ (by decide) (by norm_num)
    | exact pair_std H _ _ (by norm_num) (by norm_num) (by norm_num) (Tstd_pos _ _ (by norm_num))
        (Cstd _ _ (by decide))

end D4Packing.CasePairs
