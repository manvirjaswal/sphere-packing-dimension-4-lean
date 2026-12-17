/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib.Algebra.Order.Chebyshev
import D4Packing.StatementDefs

/-!
# A deficit of five vectors, in the proof of Lemma 3.2

For unit vectors `z_i` of `ℝ⁴` with pairwise inner products at most `1/2`, put
`d_ij = 1/2 − ⟨z_i, z_j⟩`. As in the step "A deficit of five vectors" of the proof, the sum of
`d_ij` over the ordered pairs of any five of them is at least `3/2`, that is `Σ_{i<j} d_ij ≥ 3/4`
(`five_deficit`), and over `n ≥ 5` of them it is at least `3n(n − 1)/40`, that is
`Σ_{i<j} d_ij ≥ 3n(n − 1)/80` (`avg_deficit`). Here `E` denotes `ℝ⁴`.
-/

namespace D4Packing.CapLemma

open Finset

local notation "E" => EuclideanSpace ℝ (Fin 4)

/-- `d_ij = 1/2 − ⟨z_i, z_j⟩` for `i ≠ j`, and `0` for `i = j`. -/
noncomputable def dd (z : ℕ → E) (i j : ℕ) : ℝ := if i = j then 0 else 1 / 2 - inner ℝ (z i) (z j)

/-- The deficit `Σ_{i, j ∈ S} d_ij` of a set `S` of indices, over ordered pairs. -/
noncomputable def defi (z : ℕ → E) (S : Finset ℕ) : ℝ := ∑ i ∈ S, ∑ j ∈ S, dd z i j

/-- The expansion of `|Σ_i c_iz_i|²` used for the deficit and for `Γ(v)`. -/
theorem gram_expand (z : ℕ → E) (S : Finset ℕ) (hu : ∀ i ∈ S, ‖z i‖ = 1) (c : ℕ → ℝ) :
    ‖∑ i ∈ S, c i • z i‖ ^ 2 =
      (∑ i ∈ S, c i) ^ 2 / 2 + (∑ i ∈ S, c i ^ 2) / 2 - ∑ i ∈ S, ∑ j ∈ S, c i * c j * dd z i j := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right]
  have pt : ∀ i ∈ S, ∀ j ∈ S, c j * (c i * inner ℝ (z i) (z j)) =
      c i * c j / 2 + (if i = j then c i * c j / 2 else 0) - c i * c j * dd z i j := by
    intro i hi j _
    by_cases hij : i = j
    · subst hij
      have h0 : dd z i i = 0 := by simp [dd]
      rw [h0, real_inner_self_eq_norm_sq, hu i hi, ite_eq_left rfl]; ring
    · simp only [dd, hij, ite_false]; ring
  rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => pt i hi j hj))]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have A : ∑ i ∈ S, ∑ j ∈ S, c i * c j / 2 = (∑ i ∈ S, c i) ^ 2 / 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl (fun i _ => by rw [Finset.sum_div])
  have B : ∑ i ∈ S, ∑ j ∈ S, (if i = j then c i * c j / 2 else 0) = (∑ i ∈ S, c i ^ 2) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.sum_ite_eq S i (fun j => c i * c j / 2), ite_eq_left hi, sq]
  rw [A, B]

/-- The step `J ≥ 3u_iu_j` of the deficit bound, for two distinct indices of five. -/
theorem J_ge (S : Finset ℕ) (hS : S.card = 5) (u : ℕ → ℝ) {i j : ℕ} (hi : i ∈ S) (hj : j ∈ S)
    (hij : i ≠ j) :
    3 * (u i * u j) ≤ (∑ k ∈ S, u k ^ 2) + (∑ k ∈ S, u k) ^ 2 := by
  have hj' : j ∈ S.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩
  set R := (S.erase i).erase j with hR
  have hRc : R.card = 3 := by
    rw [hR, Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hi, hS]
  have s1 : ∑ k ∈ S, u k = u i + (u j + ∑ k ∈ R, u k) := by
    rw [← Finset.add_sum_erase S u hi, ← Finset.add_sum_erase (S.erase i) u hj']
  have s2 : ∑ k ∈ S, u k ^ 2 = u i ^ 2 + (u j ^ 2 + ∑ k ∈ R, u k ^ 2) := by
    rw [← Finset.add_sum_erase S (fun k => u k ^ 2) hi,
        ← Finset.add_sum_erase (S.erase i) (fun k => u k ^ 2) hj']
  have cs : (∑ k ∈ R, u k) ^ 2 ≤ 3 * ∑ k ∈ R, u k ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := R) (f := u)
    rw [hRc] at this; exact_mod_cast this
  rw [s1, s2]
  set σ := ∑ k ∈ R, u k
  set Q := ∑ k ∈ R, u k ^ 2
  nlinarith [sq_nonneg (u i - u j), sq_nonneg (σ + 3 * (u i + u j) / 4)]

/-- Any five of the vectors have `Σ_{i<j} d_ij ≥ 3/4`, written over ordered pairs as `3/2`. -/
theorem five_deficit (z : ℕ → E) (S : Finset ℕ) (hS : S.card = 5) (hu : ∀ i ∈ S, ‖z i‖ = 1)
    (hp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → inner ℝ (z i) (z j) ≤ 1 / 2) : 3 / 2 ≤ defi z S := by
  -- a nontrivial linear relation among five vectors of ℝ⁴
  have hli : ¬ LinearIndependent ℝ (fun i : S => z i) := by
    intro h
    have := h.fintype_card_le_finrank
    simp [finrank_euclideanSpace, hS] at this
  obtain ⟨g, hg, i0, hi0⟩ := Fintype.not_linearIndependent_iff.mp hli
  set u : ℕ → ℝ := fun i => if h : i ∈ S then g ⟨i, h⟩ else 0 with hudef
  have hsum : ∑ i ∈ S, u i • z i = 0 := by
    rw [← hg, ← Finset.sum_attach S]
    rw [Finset.univ_eq_attach]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp [hudef, x.2]
  have hexp := gram_expand z S hu u
  rw [hsum, norm_zero] at hexp
  set J := (∑ k ∈ S, u k ^ 2) + (∑ k ∈ S, u k) ^ 2 with hJ
  have hdd : ∑ i ∈ S, ∑ j ∈ S, u i * u j * dd z i j = J / 2 := by
    rw [hJ]; nlinarith [hexp]
  have hJpos : 0 < J := by
    have h0 : u i0 ≠ 0 := by simp [hudef, i0.2, hi0]
    have : u i0 ^ 2 ≤ ∑ k ∈ S, u k ^ 2 :=
      Finset.single_le_sum (f := fun k => u k ^ 2) (fun k _ => sq_nonneg _) i0.2
    have : 0 < u i0 ^ 2 := by positivity
    nlinarith [sq_nonneg (∑ k ∈ S, u k)]
  have hle : ∑ i ∈ S, ∑ j ∈ S, u i * u j * dd z i j ≤ ∑ i ∈ S, ∑ j ∈ S, J / 3 * dd z i j := by
    apply Finset.sum_le_sum; intro i hi; apply Finset.sum_le_sum; intro j hj
    by_cases hij : i = j
    · simp [dd, hij]
    · have hd : 0 ≤ dd z i j := by simp only [dd, ite_eq_right hij]; linarith [hp i hi j hj hij]
      have := J_ge S hS u hi hj hij
      rw [← hJ] at this
      nlinarith
  have hR : ∑ i ∈ S, ∑ j ∈ S, J / 3 * dd z i j = J / 3 * defi z S := by
    unfold defi; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])
  rw [hdd, hR] at hle
  nlinarith

/-- Each pair of `n` indices lies in `C(n − 2, 3)` of their five-element subsets. -/
theorem card_five_containing (n : ℕ) {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    ((powersetCard 5 (range n)).filter (fun S => i ∈ S ∧ j ∈ S)).card = (n - 2).choose 3 := by
  set X := ((range n).erase i).erase j with hX
  have hXc : X.card = n - 2 := by
    have hjX : j ∈ (range n).erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_range.mpr hj⟩
    rw [hX, Finset.card_erase_of_mem hjX, Finset.card_erase_of_mem (Finset.mem_range.mpr hi),
      Finset.card_range]
    omega
  rw [← hXc, ← Finset.card_powersetCard]
  apply Finset.card_nbij' (fun S => (S.erase i).erase j) (fun T => insert i (insert j T))
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hS
    obtain ⟨⟨hsub, hcard⟩, hiS, hjS⟩ := hS
    simp only [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [hX, Finset.mem_erase] at hx ⊢
      exact ⟨hx.1, hx.2.1, hsub hx.2.2⟩
    · rw [Finset.card_erase_of_mem (by simp [Finset.mem_erase, Ne.symm hij, hjS]),
        Finset.card_erase_of_mem hiS, hcard]
  · intro T hT
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hT
    obtain ⟨hsub, hcard⟩ := hT
    have hjT : j ∉ T := fun h => by have := hsub h; simp [hX] at this
    have hiT : i ∉ insert j T := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hij, fun h => by have := hsub h; simp [hX] at this⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨?_, ?_⟩, by simp, by simp⟩
    · intro x hx
      simp only [Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hx
      · simpa using hi
      · simpa using hj
      · have := hsub hx; simp only [hX, Finset.mem_erase] at this; exact this.2.2
    · rw [Finset.card_insert_of_notMem hiT, Finset.card_insert_of_notMem hjT, hcard]
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter] at hS
    obtain ⟨-, hiS, hjS⟩ := hS
    simp only
    rw [Finset.insert_erase (by simp [Finset.mem_erase, Ne.symm hij, hjS]), Finset.insert_erase hiS]
  · intro T hT
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hT
    obtain ⟨hsub, -⟩ := hT
    have hjT : j ∉ T := fun h => by have := hsub h; simp [hX] at this
    have hiT : i ∉ insert j T := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hij, fun h => by have := hsub h; simp [hX] at this⟩
    simp only
    rw [Finset.erase_insert hiT, Finset.erase_insert hjT]

/-- Averaging over the five-element subsets: over `n ≥ 5` of the vectors,
`Σ_{i<j} d_ij ≥ 3n(n − 1)/80`, written over ordered pairs as `3n(n − 1)/40`. -/
theorem avg_deficit (z : ℕ → E) (n : ℕ) (hn : 5 ≤ n) (hu : ∀ i < n, ‖z i‖ = 1)
    (hp : ∀ i < n, ∀ j < n, i ≠ j → inner ℝ (z i) (z j) ≤ 1 / 2) :
    3 * (n : ℝ) * (n - 1) / 40 ≤ defi z (range n) := by
  set P := powersetCard 5 (range n)
  -- each five-element subset has deficit at least `3/2`
  have hlow : (3 / 2 : ℝ) * P.card ≤ ∑ S ∈ P, defi z S := by
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    apply five_deficit z S hS.2
    · intro i hi; exact hu i (Finset.mem_range.mp (hS.1 hi))
    · intro i hi j hj hij; exact hp i (Finset.mem_range.mp (hS.1 hi)) j (Finset.mem_range.mp
        (hS.1 hj)) hij
  -- each pair lies in `C(n − 2, 3)` of the five-element subsets
  have hcount : ∑ S ∈ P, defi z S = ((n - 2).choose 3 : ℝ) * defi z (range n) := by
    have step1 : ∀ S ∈ P, defi z S =
        ∑ i ∈ range n, ∑ j ∈ range n, (if i ∈ S ∧ j ∈ S then dd z i j else 0) := by
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      have hinter : range n ∩ S = S := Finset.inter_eq_right.mpr hS.1
      have hF : ∀ F : ℕ → ℝ, ∑ i ∈ S, F i = ∑ i ∈ range n, (if i ∈ S then F i else 0) := by
        intro F; rw [Finset.sum_ite_mem, hinter]
      unfold defi
      rw [hF (fun i => ∑ j ∈ S, dd z i j)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hF (fun j => dd z i j)]
      by_cases hiS : i ∈ S
      · simp [hiS]
      · simp [hiS]
    rw [Finset.sum_congr rfl step1, Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := P)]
    unfold defi
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    by_cases hij : i = j
    · simp [dd, hij]
    · rw [card_five_containing n (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij]
  have hP : (P.card : ℝ) * 20 = (n : ℝ) * (n - 1) * (n - 2).choose 3 := by
    rw [Finset.card_powersetCard, Finset.card_range]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    have h1 := Nat.add_one_mul_choose_eq (k + 4) 4
    have h2 := Nat.add_one_mul_choose_eq (k + 3) 3
    have e : k + 5 - 2 = k + 3 := by omega
    rw [e]
    have h1' : ((k + 5 : ℕ) : ℝ) * ((k + 4).choose 4 : ℕ) = ((k + 5).choose 5 : ℕ) * 5 := by
      exact_mod_cast h1
    have h2' : ((k + 4 : ℕ) : ℝ) * ((k + 3).choose 3 : ℕ) = ((k + 4).choose 4 : ℕ) * 4 := by
      exact_mod_cast h2
    push_cast at h1' h2' ⊢
    nlinarith [h1', h2']
  have hc : (0 : ℝ) < (n - 2).choose 3 := by
    have : 0 < (n - 2).choose 3 := Nat.choose_pos (by omega)
    exact_mod_cast this
  rw [hcount] at hlow
  have : (3 / 2 : ℝ) * P.card * 20 ≤ ((n - 2).choose 3 : ℝ) * defi z (range n) * 20 := by nlinarith
  rw [mul_assoc, hP] at this
  nlinarith

end D4Packing.CapLemma
