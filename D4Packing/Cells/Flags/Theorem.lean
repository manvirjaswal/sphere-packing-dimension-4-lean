/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Cells.Flags.Defs

/-!
# Theorem 2.4 from Lemmas 2.2 and 2.7 and the inequalities (2.4)–(2.7)

Theorem 2.4 (`thm_flags`) is proved from the statements of Lemma 2.2 (`LemSites`, parts (b) and
(c)), of Lemma 2.7 (`LemLaw`) and of the inequalities (2.4)–(2.7) for the `F` of (2.1)
(`Ineqs24to27`), with Lemma 2.6 and Proposition 2.8: by Lemma 2.7 the sum of `D h F` over the orders
is a positive multiple of the expectation of `F(a, b, c, d)` under successive deletion, which
Proposition 2.8 bounds below by `0`. On an order, `s_i = 2 − L_{i+1}` of the value of its
initial face with `i + 1` sites.
-/

namespace D4Packing.CellBounds

open D4Packing.PackingBounds

open Real Finset

theorem Lm2 (x : ℝ) : Lm 2 x = 1 - x := by unfold Lm; norm_num

theorem Lm_one (m : ℕ) (hm : 3 ≤ m) : Lm m 1 = 0 := by unfold Lm; simp

theorem Fabcd_111 (a : ℝ) : Fabcd a 1 1 1 = Fs (1 + a) 2 2 2 := by
  simp [Fabcd, Lm_one]

theorem Fabcd_11 (a b : ℝ) : Fabcd a b 1 1 = Fs (1 + a) (2 - Lm 3 b) 2 2 := by
  simp [Fabcd, Lm_one]

theorem Fabcd_1 (a b c : ℝ) : Fabcd a b c 1 = Fs (1 + a) (2 - Lm 3 b) (2 - Lm 4 c) 2 := by
  simp [Fabcd, Lm_one]

/-- `s = 2 − L_ℓ(χ)` for a face with `ℓ` sites, squared circumradius `s` and value `χ`. -/
theorem s_eq_x {κ : Type} [Fintype κ] [DecidableEq κ] {u : κ → V4} (hu : ∃ q s, Face u q s) :
    sOf u = 2 - Lm (Fintype.card κ) (xOf u) := by
  obtain ⟨q', hF'⟩ := sOf_spec hu
  rw [xOf, Lm_xval hF'.lt2 (E_nonneg hF')]; ring

theorem s_eq_x2 {κ : Type} [Fintype κ] [DecidableEq κ] {u : κ → V4} (hu : ∃ q s, Face u q s)
    (h2 : Fintype.card κ = 2) : sOf u = 1 + xOf u := by
  rw [s_eq_x hu, h2, Lm2]; ring

/-- The proof of Theorem 2.4 from the statements of Lemma 2.2, Lemma 2.7 and (2.4)–(2.7). -/
theorem thm_flags (hsites : LemSites) (hlaw : LemLaw) (hineq : Ineqs24to27) : ThmFlags := by
  intro ι _ _ X v hS
  obtain ⟨o, r, hr, hd⟩ := hS.small
  -- Lemma 2.2 (c): the circumcenter `q` in the span, with `o − q` orthogonal to the span
  obtain ⟨-, -, ⟨q, ρ, ⟨hq, hρ⟩, horth, -⟩, -⟩ :=
    hsites ι X v hS.packing hS.inj hS.mem hS.card2 o r hr hd
  have hρr : ρ < √2 := by
    have h0 : 0 < Fintype.card ι := by have := hS.card2; omega
    obtain ⟨i0⟩ := Fintype.card_pos_iff.mp h0
    have hmem : v i0 -ᵥ q ∈ (affineSpan ℝ (Set.range v)).direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ ⟨i0, rfl⟩) hq
    have hperp := horth _ hmem
    have e : v i0 - o = (v i0 - q) - (o - q) := by abel
    have hperp' : inner ℝ (v i0 - q) (o - q) = 0 := by rw [real_inner_comm]; exact hperp
    have hsq : r ^ 2 = ρ ^ 2 + ‖o - q‖ ^ 2 := by
      have := norm_sub_sq_real (v i0 - q) (o - q)
      rw [← e, hperp', ← dist_eq_norm, hd i0, ← dist_eq_norm, hρ i0] at this
      linarith
    have hρ0 : 0 ≤ ρ := by rw [← hρ i0]; exact dist_nonneg
    have hr0 : 0 ≤ r := by rw [← hd i0]; exact dist_nonneg
    have : ρ ≤ r := by nlinarith [sq_nonneg ‖o - q‖]
    linarith
  have hface : ∃ q s, Face v q s :=
    ⟨q, ρ ^ 2, face_of_small hsites hS.packing hS.inj hS.mem hS.card2 hq hρr hρ⟩
  have hexp := prop_scalar hineq v hface hS.card2 hS.card5
  obtain ⟨K, hK, l2, l3, l4, l5⟩ := hlaw ι X v hS
  unfold orderSum
  unfold expF at hexp
  split_ifs at hexp ⊢ with c2 c3 c4
  · -- k = 1
    rw [c2]
    have e := l2 c2
    have hs := s_eq_x2 hface c2
    have : 2 * (Dfun 1 (sOf v) 2 2 2 * √(sOf v) * Fs (sOf v) 2 2 2) = K * Fabcd (xOf v) 1 1 1 := by
      rw [Fabcd_111, ← hs, e]; ring
    rw [this]; exact mul_nonneg hK.le hexp
  · -- k = 2
    rw [c3]
    have D := delFacts hface (by omega)
    have key : ∀ i, 2 * (Dfun (3 - 1) (sOf (del v i)) (sOf v) 2 2 * √(sOf (del v i)) *
        Fs (sOf (del v i)) (sOf v) 2 2) = K * (wOf v i * Fabcd (xOf (del v i)) (xOf v) 1 1) := by
      intro i
      have e := l3 c3 i
      have hs1 := s_eq_x2 (D.sub i) (by simp [card_del, c3])
      have hs2 := s_eq_x hface
      rw [c3] at hs2
      rw [Fabcd_11, ← hs1, ← hs2]
      norm_num only at e ⊢
      rw [e]; ring
    rw [sum_congr rfl (fun i _ => key i), ← mul_sum]
    exact mul_nonneg hK.le hexp
  · -- k = 3
    rw [c4]
    have D := delFacts hface (by omega)
    have key : ∀ i j, 2 * (Dfun (4 - 1) (sOf (del (del v i) j)) (sOf (del v i)) (sOf v) 2 *
        √(sOf (del (del v i) j)) * Fs (sOf (del (del v i) j)) (sOf (del v i)) (sOf v) 2) =
        K * (wOf v i * (wOf (del v i) j *
          Fabcd (xOf (del (del v i) j)) (xOf (del v i)) (xOf v) 1)) := by
      intro i j
      have e := l4 c4 i j
      have Di := delFacts (D.sub i) (by simp [card_del, c4])
      have hs1 := s_eq_x2 (Di.sub j) (by simp [card_del, c4])
      have hs2 := s_eq_x (D.sub i)
      rw [card_del, c4] at hs2
      have hs3 := s_eq_x hface
      rw [c4] at hs3
      rw [Fabcd_1, ← hs1, ← hs2, ← hs3]
      norm_num only at e ⊢
      rw [e]; ring
    have : ∑ i, ∑ j, 2 * (Dfun (4 - 1) (sOf (del (del v i) j)) (sOf (del v i)) (sOf v) 2 *
        √(sOf (del (del v i) j)) * Fs (sOf (del (del v i) j)) (sOf (del v i)) (sOf v) 2) =
        K * lev4 Fabcd v 1 := by
      unfold lev4 lev3
      simp only [mul_sum]
      apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
      rw [key i j]
    rw [this]; exact mul_nonneg hK.le hexp
  · -- k = 4
    have c5 : Fintype.card ι = 5 := by have := hS.card5; have := hS.card2; omega
    rw [c5]
    have D := delFacts hface (by omega)
    have key : ∀ i j l, 2 * (Dfun (5 - 1) (sOf (del (del (del v i) j) l)) (sOf (del (del v i) j))
        (sOf (del v i)) (sOf v) * √(sOf (del (del (del v i) j) l)) *
        Fs (sOf (del (del (del v i) j) l)) (sOf (del (del v i) j)) (sOf (del v i)) (sOf v)) =
        K * (wOf v i * (wOf (del v i) j * (wOf (del (del v i) j) l *
          Fabcd (xOf (del (del (del v i) j) l)) (xOf (del (del v i) j)) (xOf (del v i))
              (xOf v)))) := by
      intro i j l
      have e := l5 c5 i j l
      have Di := delFacts (D.sub i) (by simp [card_del, c5])
      have Dij := delFacts (Di.sub j) (by simp [card_del, c5])
      have hs1 := s_eq_x2 (Dij.sub l) (by simp [card_del, c5])
      have hs2 := s_eq_x (Di.sub j)
      rw [card_del, card_del, c5] at hs2
      have hs3 := s_eq_x (D.sub i)
      rw [card_del, c5] at hs3
      have hs4 := s_eq_x hface
      rw [c5] at hs4
      unfold Fabcd
      rw [← hs1, ← hs2, ← hs3, ← hs4]
      norm_num only at e ⊢
      rw [e]; ring
    have : ∑ i, ∑ j, ∑ l, 2 * (Dfun (5 - 1) (sOf (del (del (del v i) j) l)) (sOf (del (del v i) j))
        (sOf (del v i)) (sOf v) * √(sOf (del (del (del v i) j) l)) *
        Fs (sOf (del (del (del v i) j) l)) (sOf (del (del v i) j)) (sOf (del v i)) (sOf v)) =
        K * lev5 Fabcd v := by
      unfold lev5 lev4 lev3
      simp only [mul_sum]
      apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; apply sum_congr rfl; intro l _
      rw [key i j l]
    rw [this]; exact mul_nonneg hK.le hexp

end D4Packing.CellBounds
