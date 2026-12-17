/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Bridge.CoverBlock

/-!
# The order of the vectors in the search for Lemma D.6

The first step of the proof of Lemma D.6 (Section D.6): removing from `k` vectors one whose pairs
carry the largest part of the line energy leaves at most `(k − 2)/k` times the line energy of the
`k`, so the first `k` vectors of a suitable order have line energy at most `k(k − 1)/132` times that
of all 12 (`chain`).
-/

namespace D4Packing.Bridge
open Finset
noncomputable section

/-- The indices `i < k`. -/
def lt12 (k : ℕ) : Finset (Fin 12) := Finset.univ.filter fun i => i.val < k

theorem mem_lt12 {k : ℕ} {i : Fin 12} : i ∈ lt12 k ↔ i.val < k := by simp [lt12]

theorem card_lt12 : ∀ m : Fin 13, (lt12 m.val).card = m.val := by decide

/-- Removing from the vectors with index in `S` one whose pairs carry the largest part of the line
energy leaves at most `(m − 2)/m` times the line energy, `m = |S|`. -/
theorem exists_erase (v : Fin 12 → E4) (S : Finset (Fin 12)) (m : ℕ)
    (hm : S.card = m) (h2 : 2 ≤ m) :
    ∃ x ∈ S, (m : ℝ) * EnS v (S.erase x) ≤ ((m : ℝ) - 2) * EnS v S := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hrow : ∃ x ∈ S, EnS v S ≤ (m : ℝ) * ∑ j ∈ S, gE v x j := by
    by_contra hcon
    push Not at hcon
    have h1 := Finset.sum_lt_sum_of_nonempty hne hcon
    rw [← Finset.mul_sum, Finset.sum_const, hm, nsmul_eq_mul] at h1
    unfold EnS at h1
    exact lt_irrefl _ h1
  obtain ⟨x, hx, hrowx⟩ := hrow
  refine ⟨x, hx, ?_⟩
  have e : EnS v (S.erase x) = EnS v S - 2 * ∑ j ∈ S, gE v x j := by
    unfold EnS
    have inner_e : ∀ i, ∑ j ∈ S.erase x, gE v i j = ∑ j ∈ S, gE v i j - gE v i x := fun i =>
      Finset.sum_erase_eq_sub hx
    rw [Finset.sum_congr rfl fun i _ => inner_e i, Finset.sum_erase_eq_sub hx,
      Finset.sum_sub_distrib, gE_self, Finset.sum_congr rfl fun i _ => gE_symm v i x]
    ring
  rw [e]
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  nlinarith

theorem gE_comp (u : Fin 12 → E4) (τ : Equiv.Perm (Fin 12)) (i j : Fin 12) :
    gE (u ∘ τ) i j = gE u (τ i) (τ j) := by
  unfold gE
  by_cases h : i = j
  · subst h; simp
  · rw [ite_eq_left h, ite_eq_left (fun h' => h (τ.injective h'))]
    rfl

theorem enS_comp (u : Fin 12 → E4) (τ : Equiv.Perm (Fin 12)) (S : Finset (Fin 12)) :
    EnS (u ∘ τ) S = EnS u (S.map τ.toEmbedding) := by
  unfold EnS
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun j _ => gE_comp u τ i j

theorem swap_lt {x y i : Fin 12} {j : ℕ} (hx : x.val < j) (hy : y.val < j) :
    (Equiv.swap x y i).val < j ↔ i.val < j := by
  rcases eq_or_ne i x with rfl | h1
  · rw [Equiv.swap_apply_left]; exact ⟨fun _ => hx, fun _ => hy⟩
  · rcases eq_or_ne i y with rfl | h2
    · rw [Equiv.swap_apply_right]; exact ⟨fun _ => hy, fun _ => hx⟩
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem map_swap_same {x y : Fin 12} {j : ℕ} (hx : x.val < j) (hy : y.val < j) :
    (lt12 j).map (Equiv.swap x y).toEmbedding = lt12 j := by
  ext i
  rw [Finset.mem_map_equiv, Equiv.symm_swap, mem_lt12, mem_lt12]
  exact swap_lt hx hy

theorem map_swap_erase {x y : Fin 12} {k : ℕ} (hx : x.val < k + 1) (hy : y.val = k) :
    (lt12 k).map (Equiv.swap x y).toEmbedding = (lt12 (k + 1)).erase x := by
  ext i
  rw [Finset.mem_map_equiv, Equiv.symm_swap, mem_lt12, Finset.mem_erase, mem_lt12]
  rcases eq_or_ne i x with rfl | h1
  · rw [Equiv.swap_apply_left]
    constructor
    · intro h; omega
    · intro h; exact absurd rfl h.1
  · rcases eq_or_ne i y with rfl | h2
    · rw [Equiv.swap_apply_right]
      have hne : x.val ≠ i.val := fun h => h1 (Fin.ext h.symm)
      constructor
      · intro _; exact ⟨h1, by omega⟩
      · intro _; omega
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hne : i.val ≠ y.val := fun h => h2 (Fin.ext h)
      constructor
      · intro h; exact ⟨h1, by omega⟩
      · intro h; have := h.2; omega

/-- An order of the vectors in which, for every `j ≥ k`, the first `j` have line energy at most
`j(j − 1)/132` times that of all 12. -/
def ChainFrom (v : Fin 12 → E4) (k : ℕ) : Prop :=
  ∃ π : Equiv.Perm (Fin 12), ∀ j, k ≤ j → j ≤ 12 →
    132 * EnS (v ∘ π) (lt12 j) ≤ (j : ℝ) * ((j : ℝ) - 1) * EnS v Finset.univ

theorem lt12_twelve : lt12 12 = Finset.univ := by decide

theorem chain_base (v : Fin 12 → E4) : ChainFrom v 12 := by
  refine ⟨1, fun j h1 h2 => ?_⟩
  have hj : j = 12 := by omega
  subst hj
  rw [lt12_twelve]
  have e : v ∘ ((1 : Equiv.Perm (Fin 12)) : Fin 12 → Fin 12) = v := rfl
  rw [e]
  norm_num

theorem chain_step (v : Fin 12 → E4) (k : ℕ) (hk1 : 1 ≤ k) (hk : k + 1 ≤ 12)
    (h : ChainFrom v (k + 1)) :
    ChainFrom v k := by
  obtain ⟨π, hπ⟩ := h
  have hcard : (lt12 (k + 1)).card = k + 1 := card_lt12 ⟨k + 1, by omega⟩
  obtain ⟨x, hx, hxe⟩ := exists_erase (v ∘ π) (lt12 (k + 1)) (k + 1) hcard (by omega)
  have hxv : x.val < k + 1 := mem_lt12.mp hx
  set y : Fin 12 := ⟨k, by omega⟩ with hy
  refine ⟨(Equiv.swap x y).trans π, fun j h1 h2 => ?_⟩
  have ecomp : v ∘ ((Equiv.swap x y).trans π : Fin 12 → Fin 12) = (v ∘ π) ∘ (Equiv.swap x y) := rfl
  rw [ecomp, enS_comp]
  rcases Nat.eq_or_lt_of_le h1 with hjk | hjk
  · subst hjk
    rw [map_swap_erase hxv rfl]
    have hB := hπ (k + 1) le_rfl hk
    have hE0 : 0 ≤ EnS v Finset.univ :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => gE_nonneg v i j
    push_cast at hxe hB
    have hk0 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hB' := mul_le_mul_of_nonneg_left hB (by linarith : (0 : ℝ) ≤ (k : ℝ) + 1 - 2)
    have h1' : ((k : ℝ) + 1) * (132 * EnS (v ∘ π) ((lt12 (k + 1)).erase x))
        ≤ ((k : ℝ) + 1) * ((k : ℝ) * ((k : ℝ) - 1) * EnS v Finset.univ) := by
      linarith
    exact le_of_mul_le_mul_left h1' (by linarith)
  · rw [map_swap_same (by omega) (by simp [hy]; omega)]
    exact hπ j hjk h2

theorem chain_all (v : Fin 12 → E4) : ∀ d, d ≤ 11 → ChainFrom v (12 - d)
  | 0, _ => chain_base v
  | d + 1, h => by
      have ih := chain_all v d (by omega)
      have e : 12 - d = (12 - (d + 1)) + 1 := by omega
      rw [e] at ih
      exact chain_step v (12 - (d + 1)) (by omega) (by omega) ih

/-- The order of the proof of Lemma D.6: every 12 vectors can be ordered so that for every
`k = 1, …, 12` the first `k` have line energy at most `k(k − 1)/132` times that of all 12. -/
theorem chain (v : Fin 12 → E4) : ChainFrom v 1 := chain_all v 11 le_rfl

end

end D4Packing.Bridge
