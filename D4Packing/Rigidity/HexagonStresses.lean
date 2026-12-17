/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib.Algebra.Order.Chebyshev
import D4Packing.StatementDefs
import D4Packing.Rigidity.RootMoments

/-!
# The hexagon stresses of the 24-cell

Steps of the proof of Lemma 5.4. The 96 edges fall into 16 hexagons, and the six rows of `M` over
a hexagon add up to `0` (`stress`); with the inequality for six numbers of sum `0` (`six_sum`) this
gives `‖Mv‖² ≤ 6‖(Mv)₊‖²` (`stress_ineq`). Also sums over the ordered adjacent pairs, using that
each root has 8 neighbors.
-/

open Matrix Finset

namespace D4Packing.Rigidity

/-! ### Six numbers of sum 0 -/

/-- The inequality `Σ x² ≤ 6 Σ x₊²` for a list of 6 numbers with sum `0` of the proof of
Lemma 5.4; the paper's condition of at most 5 positive entries follows from the sum. -/
lemma six_sum (x : Fin 6 → ℝ) (h : ∑ i, x i = 0) :
    ∑ i, x i ^ 2 ≤ 6 * ∑ i, (max (x i) 0) ^ 2 := by
  set p : Fin 6 → ℝ := fun i => max (x i) 0 with hp
  set n : Fin 6 → ℝ := fun i => max (-(x i)) 0 with hn
  have hx : ∀ i, x i = p i - n i := by
    intro i
    simp only [hp, hn]
    rcases le_total 0 (x i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith : -(x i) ≤ 0)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -(x i))]; ring
  have hsq : ∀ i, x i ^ 2 = p i ^ 2 + n i ^ 2 := by
    intro i
    simp only [hp, hn]
    rcases le_total 0 (x i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith : -(x i) ≤ 0)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -(x i))]; ring
  have hp0 : ∀ i, 0 ≤ p i := fun i => le_max_right _ _
  have hn0 : ∀ i, 0 ≤ n i := fun i => le_max_right _ _
  have hpn : ∑ i, p i = ∑ i, n i := by
    have : ∑ i, x i = ∑ i, p i - ∑ i, n i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => hx i
    linarith
  have hn2 : ∑ i, n i ^ 2 ≤ (∑ i, n i) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => hn0 j) (Finset.mem_univ i)) (hn0 i)
  obtain ⟨i0, hi0⟩ : ∃ i0, x i0 ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have : 0 < ∑ i, x i := Finset.sum_pos (fun i _ => hcon i) Finset.univ_nonempty
    linarith
  have hpi0 : p i0 = 0 := max_eq_right hi0
  have hpsum : ∑ i, p i = ∑ i ∈ Finset.univ.erase i0, p i := by
    rw [← Finset.add_sum_erase Finset.univ p (Finset.mem_univ i0), hpi0, zero_add]
  have hcs : (∑ i ∈ Finset.univ.erase i0, p i) ^ 2
      ≤ 5 * ∑ i ∈ Finset.univ.erase i0, p i ^ 2 := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase i0) (f := p)
    have hc : (Finset.univ.erase i0).card = 5 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [hc] at h1
    exact_mod_cast h1
  have hp2 : ∑ i ∈ Finset.univ.erase i0, p i ^ 2 ≤ ∑ i, p i ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun i _ _ => sq_nonneg _)
  have hxsum : ∑ i, x i ^ 2 = ∑ i, p i ^ 2 + ∑ i, n i ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hsq i
  rw [hxsum]
  rw [← hpn, hpsum] at hn2
  linarith

lemma six_sum' (a b c d e f : ℝ) (h : a + b + c + d + e + f = 0) :
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2
      ≤ 6 * ((max a 0) ^ 2 + (max b 0) ^ 2 + (max c 0) ^ 2 + (max d 0) ^ 2 + (max e 0) ^ 2
        + (max f 0) ^ 2) := by
  have h7 := six_sum ![a, b, c, d, e, f] (by simp [Fin.sum_univ_six]; linarith)
  simp [Fin.sum_univ_six] at h7
  linarith

/-! ### Edge sums -/

lemma edgeSum_le (F G : Fin 24 → Fin 24 → ℝ) (h : ∀ i j, adjZ i j → F i j ≤ G i j) :
    edgeSum F ≤ edgeSum G := by
  unfold edgeSum
  refine Finset.sum_le_sum fun e _ => ?_
  split_ifs with he
  · exact h _ _ he
  · exact le_refl _

lemma edgeSum_add (F G : Fin 24 → Fin 24 → ℝ) :
    edgeSum (fun i j => F i j + G i j) = edgeSum F + edgeSum G := by
  unfold edgeSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

lemma edgeSum_mul (c : ℝ) (F : Fin 24 → Fin 24 → ℝ) :
    edgeSum (fun i j => c * F i j) = c * edgeSum F := by
  unfold edgeSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

lemma edgeSum_sum (m : ℕ) (F : ℕ → Fin 24 → Fin 24 → ℝ) :
    edgeSum (fun i j => ∑ k ∈ range m, F k i j) = ∑ k ∈ range m, edgeSum (F k) := by
  unfold edgeSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

lemma adjZ_comm (i j : Fin 24) : adjZ i j ↔ adjZ j i := ⟨adjZ_symm i j, adjZ_symm j i⟩

lemma degree_real (i : Fin 24) : ∑ j : Fin 24, (if adjZ i j then (1 : ℝ) else 0) = 8 := by
  have h := congrArg (Int.cast : ℤ → ℝ) (adjZ_degree i)
  push_cast at h
  exact h

/-- Each root lies on eight edges. -/
lemma edgeSum_fst (g : Fin 24 → ℝ) : edgeSum (fun i _ => g i) = 8 * ∑ i, g i := by
  unfold edgeSum
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ∀ j : Fin 24, (if adjZ i j then g i else 0) = g i * (if adjZ i j then (1 : ℝ) else 0) := by
    intro j; split_ifs <;> simp
  simp only [this]
  rw [← Finset.mul_sum, degree_real]
  ring

lemma edgeSum_snd (g : Fin 24 → ℝ) : edgeSum (fun _ j => g j) = 8 * ∑ i, g i := by
  unfold edgeSum
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : ∀ i : Fin 24, (if adjZ i j then g j else 0) = g j * (if adjZ j i then (1 : ℝ) else 0) := by
    intro i
    by_cases h : adjZ i j
    · simp [h, (adjZ_comm i j).mp h]
    · have h' : ¬ adjZ j i := fun h2 => h ((adjZ_comm i j).mpr h2)
      simp [h, h']
  simp only [this]
  rw [← Finset.mul_sum, degree_real]
  ring

/-- The bound `2H ≤ d⁴ − P` of the proof of Lemma 5.4, with `H = Σ_edges α_i α_j`. -/
lemma edgeSum_prod_le (α : Fin 24 → ℝ) (hα : ∀ i, 0 ≤ α i) :
    edgeSum (fun i j => α i * α j) ≤ (∑ i, α i) ^ 2 - ∑ i, α i ^ 2 := by
  unfold edgeSum
  rw [Fintype.sum_prod_type]
  have h1 : (∑ i, α i) ^ 2 - ∑ i, α i ^ 2 = ∑ i, ∑ j, (if i = j then 0 else α i * α j) := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : ∀ j, (if i = j then 0 else α i * α j) = α i * α j - (if i = j then α i * α j
        else 0) := by
      intro j; split_ifs <;> simp
    simp only [h2]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]
    ring
  rw [h1]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    simp [adjZ_irrefl i]
  · simp only [ite_eq_right hij]
    split_ifs
    · exact le_refl _
    · exact mul_nonneg (hα i) (hα j)

/-- Minkowski's inequality for sums over edges, without square roots. -/
lemma edge_minkowski (p q : Fin 24 → Fin 24 → ℝ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : edgeSum (fun i j => p i j ^ 2) ≤ A ^ 2) (hq : edgeSum (fun i j => q i j ^ 2) ≤ B ^ 2) :
    edgeSum (fun i j => (p i j + q i j) ^ 2) ≤ (A + B) ^ 2 := by
  set f : Fin 24 × Fin 24 → ℝ := fun e => if adjZ e.1 e.2 then p e.1 e.2 else 0 with hf
  set g : Fin 24 × Fin 24 → ℝ := fun e => if adjZ e.1 e.2 then q e.1 e.2 else 0 with hg
  have e1 : edgeSum (fun i j => p i j ^ 2) = ∑ e, f e ^ 2 := by
    unfold edgeSum
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [hf]; split_ifs <;> simp
  have e2 : edgeSum (fun i j => q i j ^ 2) = ∑ e, g e ^ 2 := by
    unfold edgeSum
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [hg]; split_ifs <;> simp
  have e3 : edgeSum (fun i j => (p i j + q i j) ^ 2)
      = ∑ e, f e ^ 2 + 2 * ∑ e, f e * g e + ∑ e, g e ^ 2 := by
    unfold edgeSum
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [hf, hg]; split_ifs <;> ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  rw [e1] at hp
  rw [e2] at hq
  have hfg : ∑ e, f e * g e ≤ A * B := by
    have h1 : (∑ e, f e * g e) ^ 2 ≤ (A * B) ^ 2 := by
      calc (∑ e, f e * g e) ^ 2 ≤ (∑ e, f e ^ 2) * ∑ e, g e ^ 2 := hcs
        _ ≤ A ^ 2 * B ^ 2 := mul_le_mul hp hq (Finset.sum_nonneg fun e _ =>
            sq_nonneg _) (sq_nonneg A)
        _ = (A * B) ^ 2 := by ring
    by_contra hcon
    push Not at hcon
    have hAB : 0 ≤ A * B := mul_nonneg hA hB
    nlinarith
  rw [e3]
  nlinarith

/-! ### The hexagon stresses -/

/-- The six rows of `M` over the hexagon of an adjacent pair add up to `0`
([BBMB26, Lemma 7.55]). -/
lemma stress (v : Fin 24 → Fin 4 → ℝ) (i j : Fin 24) (h : adjZ i j) :
    Mop v i j + Mop v j (sub j i) + Mop v (sub j i) (sub (sub j i) j)
      + Mop v (sub (sub j i) j) (sub (sub (sub j i) j) (sub j i))
      + Mop v (sub (sub (sub j i) j) (sub j i))
          (sub (sub (sub (sub j i) j) (sub j i)) (sub (sub j i) j))
      + Mop v (sub (sub (sub (sub j i) j) (sub j i)) (sub (sub j i) j)) i = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, e6, e7⟩ := hexagon_closes i j h
  set c2 := sub j i with hc2
  set c3 := sub c2 j with hc3
  set c4 := sub c3 c2 with hc4
  set c5 := sub c4 c3 with hc5
  have u2 : ∀ a, u c2 a = u j a - u i a := fun a => u_sub i j h a
  have u3 : ∀ a, u c3 a = - u i a := fun a => by rw [hc3, u_sub j c2 h1 a, u2 a]; ring
  have u4 : ∀ a, u c4 a = - u j a := fun a => by rw [hc4, u_sub c2 c3 h2 a, u3 a, u2 a]; ring
  have u5 : ∀ a, u c5 a = u i a - u j a := fun a => by rw [hc5, u_sub c3 c4 h3 a, u4 a, u3 a]; ring
  simp only [Mop, dotProduct, Fin.sum_univ_four, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, u2, u3,
    u4, u5]
  ring

lemma edgeSum_phi (F : Fin 24 → Fin 24 → ℝ) :
    edgeSum (fun i j => F (phi (i, j)).1 (phi (i, j)).2) = edgeSum F := by
  unfold edgeSum
  rw [← Equiv.sum_comp phiEquiv (fun e => if adjZ e.1 e.2 then F e.1 e.2 else 0)]
  refine Finset.sum_congr rfl fun e _ => ?_
  show (if adjZ e.1 e.2 then F (phi e).1 (phi e).2 else 0)
    = if adjZ (phi e).1 (phi e).2 then F (phi e).1 (phi e).2 else 0
  simp only [adjZ_phi]

lemma edgeSum_iter (F : Fin 24 → Fin 24 → ℝ) (m : ℕ) :
    edgeSum (fun i j => F (phi^[m] (i, j)).1 (phi^[m] (i, j)).2) = edgeSum F := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← ih]
    exact edgeSum_phi (fun i j => F (phi^[m] (i, j)).1 (phi^[m] (i, j)).2)

attribute [local irreducible] phi in
/-- From the hexagon stresses, `‖Mv‖² ≤ 6‖(Mv)₊‖²`, norms over the edges. -/
theorem stress_ineq (v : Fin 24 → Fin 4 → ℝ) :
    edgeSum (fun i j => Mop v i j ^ 2) ≤ 6 * edgeSum (fun i j => (max (Mop v i j) 0) ^ 2) := by
  set G : Fin 24 → Fin 24 → ℝ := fun i j => Mop v i j ^ 2 with hG
  set Gp : Fin 24 → Fin 24 → ℝ := fun i j => (max (Mop v i j) 0) ^ 2 with hGp
  have h6 : (6 : ℝ) * edgeSum G
      = edgeSum (fun i j => ∑ m ∈ range 6, G (phi^[m] (i, j)).1 (phi^[m] (i, j)).2) := by
    rw [edgeSum_sum 6 (fun m i j => G (phi^[m] (i, j)).1 (phi^[m] (i, j)).2)]
    simp only [edgeSum_iter]
    simp
  have h6p : (6 : ℝ) * edgeSum Gp
      = edgeSum (fun i j => ∑ m ∈ range 6, Gp (phi^[m] (i, j)).1 (phi^[m] (i, j)).2) := by
    rw [edgeSum_sum 6 (fun m i j => Gp (phi^[m] (i, j)).1 (phi^[m] (i, j)).2)]
    simp only [edgeSum_iter]
    simp
  have hpt : ∀ i j, adjZ i j →
      ∑ m ∈ range 6, G (phi^[m] (i, j)).1 (phi^[m] (i, j)).2
        ≤ 6 * ∑ m ∈ range 6, Gp (phi^[m] (i, j)).1 (phi^[m] (i, j)).2 := by
    intro i j h
    obtain ⟨h1, h2, h3, h4, h5, e6, e7⟩ := hexagon_closes i j h
    have hs := stress v i j h
    set c2 := sub j i with hc2
    set c3 := sub c2 j with hc3
    set c4 := sub c3 c2 with hc4
    set c5 := sub c4 c3 with hc5
    have p1 : phi (i, j) = (j, c2) := by simp only [phi, ite_eq_left h, hc2]
    have p2 : phi (j, c2) = (c2, c3) := by simp only [phi, ite_eq_left h1, hc3]
    have p3 : phi (c2, c3) = (c3, c4) := by simp only [phi, ite_eq_left h2, hc4]
    have p4 : phi (c3, c4) = (c4, c5) := by simp only [phi, ite_eq_left h3, hc5]
    have p5 : phi (c4, c5) = (c5, i) := by simp only [phi, ite_eq_left h4, e6]
    have q0 : phi^[0] (i, j) = (i, j) := rfl
    have q1 : phi^[1] (i, j) = (j, c2) := p1
    have q2 : phi^[2] (i, j) = (c2, c3) :=
      (Function.iterate_succ_apply' phi 1 (i, j)).trans (by rw [q1, p2])
    have q3 : phi^[3] (i, j) = (c3, c4) :=
      (Function.iterate_succ_apply' phi 2 (i, j)).trans (by rw [q2, p3])
    have q4 : phi^[4] (i, j) = (c4, c5) :=
      (Function.iterate_succ_apply' phi 3 (i, j)).trans (by rw [q3, p4])
    have q5 : phi^[5] (i, j) = (c5, i) :=
      (Function.iterate_succ_apply' phi 4 (i, j)).trans (by rw [q4, p5])
    have h7 := six_sum' (Mop v i j) (Mop v j c2) (Mop v c2 c3) (Mop v c3 c4) (Mop v c4 c5)
      (Mop v c5 i) hs
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, q0, q1, q2, q3, q4, q5, hG, hGp,
      zero_add]
    linarith [h7]
  calc edgeSum G = (1 / 6) * (6 * edgeSum G) := by ring
    _ = (1 / 6) * edgeSum (fun i j => ∑ m ∈ range 6, G (phi^[m] (i, j)).1 (phi^[m] (i, j)).2) := by
        rw [h6]
    _ ≤ (1 / 6) * edgeSum (fun i j =>
          6 * ∑ m ∈ range 6, Gp (phi^[m] (i, j)).1 (phi^[m] (i, j)).2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact edgeSum_le _ _ hpt
    _ = 6 * edgeSum Gp := by
        rw [edgeSum_mul, ← h6p]
        ring

end D4Packing.Rigidity
