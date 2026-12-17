/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Reduction.Radial

/-!
# The three-point form of the proof of Proposition 3.7

The nonnegative form (B.2) of Appendix B, in one statement that serves both parts of
Proposition 3.7, with weights `μ_i ≥ 0` on the points, written `m i`, and vectors `ξ_i` in the
coordinates of `J_*`. `root_form` is Lemma 4.1 (b) at one index `i`, added over the degrees;
`three_core` adds these over `i` with the weights `μ_i`, and bounds the terms of the triples by
the triple test and identity (B.3). Sums over ordered triples of distinct indices are written
`dist3`, and the cosine `⟨x_i, x_j⟩` is written `cs x i j`.
-/

namespace D4Packing.Reduction

open Real Finset D4Packing.PackingBounds

/-! ## Sums over ordered pairs and triples of distinct indices -/

section sums
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem offd_symm2 (F : ι → ι → ℝ) : offd F = offd (fun i j => (F i j + F j i) / 2) := by
  have h1 : offd (fun i j => (F i j + F j i) / 2) = (1 / 2 : ℝ) * (offd F +
      offd (fun i j => F j i)) := by
    rw [← offd_add, ← offd_smul]
    exact offd_congr fun i j _ => by ring
  rw [h1, offd_swap]
  ring

theorem offd_mul (a b : ι → ℝ) :
    offd (fun i j => a i * b j) = (∑ i, a i) * (∑ j, b j) - ∑ i, a i * b i := by
  have h := sum_sum_eq_diag_add_offd (fun i j => a i * b j)
  rw [Finset.sum_mul_sum]
  linarith

/-- The sum of `G(i, j, l)` over ordered triples of distinct indices. -/
def dist3 (G : ι → ι → ι → ℝ) : ℝ := ∑ i, ∑ j, ∑ l, if i = j ∨ i = l ∨ j = l then 0 else G i j l

theorem dist3_mono {G G' : ι → ι → ι → ℝ}
    (hG : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → G i j l ≤ G' i j l) :
    dist3 G ≤ dist3 G' := by
  unfold dist3
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => ?_
  split_ifs with hc
  · exact le_refl _
  · have h1 := not_or.mp hc
    have h2 := not_or.mp h1.2
    exact hG i j l h1.1 h2.1 h2.2

theorem dist3_add (G G' : ι → ι → ι → ℝ) :
    dist3 (fun i j l => G i j l + G' i j l) = dist3 G + dist3 G' := by
  unfold dist3
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> simp

theorem dist3_swap12 (G : ι → ι → ι → ℝ) : dist3 (fun i j l => G j i l) = dist3 G := by
  unfold dist3
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => ?_
  have hc : (j = i ∨ j = l ∨ i = l) ↔ (i = j ∨ i = l ∨ j = l) := by
    constructor
    · rintro (h | h | h)
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    · rintro (h | h | h)
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
  rw [if_congr hc rfl rfl]

theorem dist3_swap23 (G : ι → ι → ι → ℝ) : dist3 (fun i j l => G i l j) = dist3 G := by
  unfold dist3
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  have hc : (i = l ∨ i = j ∨ l = j) ↔ (i = j ∨ i = l ∨ j = l) := by
    constructor
    · rintro (h | h | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h.symm)
    · rintro (h | h | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h.symm)
  rw [if_congr hc rfl rfl]

theorem sum_others (m : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    ∑ l, (if i = l ∨ j = l then 0 else m l) = (∑ l, m l) - m i - m j := by
  have e1 := sum_split_diag i m
  have e2 := sum_split_diag j (fun l => if i = l then 0 else m l)
  rw [ifneg hij] at e2
  have e3 : ∀ l, (if j = l then 0 else if i = l then 0 else m l) = (if i = l ∨ j = l then 0
      else m l) := by
    intro l
    by_cases h1 : i = l <;> by_cases h2 : j = l <;> simp [h1, h2]
  rw [Finset.sum_congr rfl (fun l _ => e3 l)] at e2
  linarith

theorem dist3_last (A : ι → ι → ℝ) (m : ι → ℝ) :
    dist3 (fun i j l => A i j * m l) = offd (fun i j => A i j * ((∑ l, m l) - m i - m j)) := by
  unfold dist3 offd
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  beta_reduce
  by_cases hij : i = j
  · simp [hij]
  · rw [ifneg hij, ← sum_others m hij, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h1 : i = l <;> by_cases h2 : j = l <;> simp [hij, h1, h2]

/-- For each first index `i`, the sum over `j, l ≠ i` splits into the terms with `j = l` and those
with `j ≠ l`. -/
theorem triple_split (G : ι → ι → ι → ℝ) :
    ∑ i, ∑ j, ∑ l, (if i = j then 0 else if i = l then 0 else G i j l)
      = offd (fun i j => G i j j) + dist3 G := by
  unfold offd dist3
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · simp [hij]
  · rw [ifneg hij]
    have e1 : ∑ l, (if i = j then 0 else if i = l then 0 else G i j l)
        = ∑ l, (if i = l then 0 else G i j l) :=
      Finset.sum_congr rfl fun l _ => by rw [ifneg hij]
    rw [e1, sum_split_diag j (fun l => if i = l then 0 else G i j l), ifneg hij]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h1 : i = l <;> by_cases h2 : j = l <;> simp [hij, h1, h2]

end sums

/-! ## The form at one index -/

/-- The cosine `x_ij = ⟨x_i, x_j⟩` of two points of a family. -/
noncomputable def cs {ι : Type} (x : ι → E4) (i j : ι) : ℝ := inner ℝ (x i) (x j)

theorem cs_comm {ι : Type} (x : ι → E4) (i j : ι) : cs x i j = cs x j i := real_inner_comm _ _

theorem cs_self {ι : Type} {x : ι → E4} (hx : ∀ i, ‖x i‖ = 1) (i : ι) : cs x i i = 1 :=
  inner_self_unit (hx i)

theorem Hk_zero (x y z : ℝ) : Hk 0 x y z = 1 := by simp [Hk]

/-- Lemma 4.1 (b) at the index `i`, applied to `J_m` with `q_j = μ_jV^(m)(x_ij)`, for `m = 0`
preceded by zeros in the coordinates of `J_*` and with `e = (ξ, 0)`, and added over `m`:
`ξᵗJ_*ξ + 2Σ_{j≠i} μ_j ξᵗJ_{*0}V^(0)(x_ij) + Σ_{j,l≠i} μ_jμ_l C(x_ij, x_il, x_jl) ≥ 0`. -/
theorem root_form (hposB : PosBHyp) (T : TripleData) (hT : T.PSD) {ι : Type} [Fintype ι]
    [DecidableEq ι]
    (x : ι → E4) (hx : ∀ i, ‖x i‖ = 1) (m : ι → ℝ) (ξ : Fin T.e → ℝ) (i : ι) :
    0 ≤ bil T.Jstar ξ ξ + 2 * ∑ j, (if i = j then 0 else m j * bil T.Jstar0 ξ (T.V 0 (cs x i j)))
      + ∑ j, ∑ l, (if i = j then 0 else if i = l then 0 else
          m j * m l * T.C (cs x i j) (cs x i l) (cs x j l)) := by
  set q : (m' : ℕ) → ι → Fin (T.s m') → ℝ :=
    fun m' j => if i = j then 0 else m j • T.V m' (cs x i j) with hq
  have hterm : ∀ (m' : ℕ) (j l : ι),
      bil (T.Jb m') (q m' j) (q m' l) * Hk m' (cs x i j) (cs x i l) (cs x j l)
        = if i = j then 0 else if i = l then 0 else
            m j * m l * (Hk m' (cs x i j) (cs x i l) (cs x j l)
              * bil (T.Jb m') (T.V m' (cs x i j)) (T.V m' (cs x i l))) := by
    intro m' j l
    simp only [hq]
    by_cases h1 : i = j
    · rw [ifpos h1, ifpos h1, bil_zero_left, zero_mul]
    · by_cases h2 : i = l
      · rw [ifneg h1, ifneg h1, ifpos h2, ifpos h2, bil_zero_right, zero_mul]
      · rw [ifneg h1, ifneg h1, ifneg h2, ifneg h2, bil_smul_left, bil_smul_right]
        ring
  have e1 : ∀ j l, (if i = j then 0 else if i = l then 0 else
        m j * m l * T.C (cs x i j) (cs x i l) (cs x j l))
      = ∑ m' ∈ range (T.d + 1), bil (T.Jb m') (q m' j) (q m' l) * Hk m' (cs x i j) (cs x i
          l) (cs x j l) := by
    intro j l
    simp only [hterm, TripleData.C]
    by_cases h1 : i = j
    · simp [h1]
    · by_cases h2 : i = l
      · simp [h2]
      · simp only [ifneg h1, ifneg h2]
        rw [Finset.mul_sum]
  have hsum : ∑ j, ∑ l, (if i = j then 0 else if i = l then 0 else
        m j * m l * T.C (cs x i j) (cs x i l) (cs x j l))
      = ∑ m' ∈ range (T.d + 1), ∑ j, ∑ l,
          bil (T.Jb m') (q m' j) (q m' l) * Hk m' (cs x i j) (cs x i l) (cs x j l) := by
    simp only [e1]
    calc ∑ j, ∑ l, ∑ m' ∈ range (T.d + 1),
            bil (T.Jb m') (q m' j) (q m' l) * Hk m' (cs x i j) (cs x i l) (cs x j l)
        = ∑ j, ∑ m' ∈ range (T.d + 1), ∑ l,
            bil (T.Jb m') (q m' j) (q m' l) * Hk m' (cs x i j) (cs x i l) (cs x j l) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  -- Lemma 4.1 (b) for the degrees `m ≥ 1`, with `e = 0`
  have hn : ∀ m' ∈ range T.d, 0 ≤ ∑ j, ∑ l,
      bil (T.Jb (m' + 1)) (q (m' + 1) j) (q (m' + 1) l)
        * Hk (m' + 1) (cs x i j) (cs x i l) (cs x j l) := by
    intro m' hm'
    exact posB_gen hposB _ (hT.2 (m' + 1) (by omega)
        (by have := Finset.mem_range.mp hm'; omega)) (m' + 1)
      (by omega) (x i) x (q (m' + 1)) (hx i) hx
  -- degree `0`: the matrix `J₀` with `e = (ξ, 0)`
  have h0 : ∑ j, ∑ l, bil (T.Jb 0) (q 0 j) (q 0 l) * Hk 0 (cs x i j) (cs x i l) (cs x j l)
      = bil (T.Jb 0) (∑ j, q 0 j) (∑ j, q 0 j) := by
    simp only [Hk_zero, mul_one]
    rw [bil_sum_left]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [bil_sum_right]
  have hM := bil_nonneg hT.1 (Sum.elim ξ (∑ j, q 0 j))
  rw [TripleData.J0, bil_fromBlocks, bil_transpose] at hM
  have hB : bil T.Jstar0 ξ (∑ j, q 0 j)
      = ∑ j, (if i = j then 0 else m j * bil T.Jstar0 ξ (T.V 0 (cs x i j))) := by
    rw [bil_sum_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hq]
    by_cases h1 : i = j
    · rw [ifpos h1, ifpos h1, bil_zero_right]
    · rw [ifneg h1, ifneg h1, bil_smul_right]
  rw [hB] at hM
  rw [hsum, Finset.sum_range_succ', h0]
  have := Finset.sum_nonneg hn
  linarith

/-- The form (B.2), added over the indices with the weights `μ_i ≥ 0`, with the triple test and
identity (B.3) applied: `0 ≤ Σ_i μ_i ξ_iᵗJ_*ξ_i + Σ_{i≠j} μ_iμ_j[½(μ_i + μ_j)C(t, t, 1)
+ (ξ_i + ξ_j)ᵗJ_{*0}V^(0)(t) + (W − μ_i − μ_j)S(t)]`, with `t = x_ij` and `W = Σ_l μ_l`. -/
theorem three_core (hposB : PosBHyp) (T : TripleData) (hT : T.PSD) {ι : Type} [Fintype ι]
    [DecidableEq ι]
    (x : ι → E4) (hx : ∀ i, ‖x i‖ = 1) (m : ι → ℝ) (hm : ∀ i, 0 ≤ m i) (ξ : ι → Fin T.e → ℝ)
    (S : ℝ → ℝ)
    (htri : ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      T.C (cs x i j) (cs x i l) (cs x j l) + T.C (cs x i j) (cs x j l) (cs x i l)
        + T.C (cs x i l) (cs x j l) (cs x i j) ≤ S (cs x i j) + S (cs x i l) + S (cs x j l)) :
    0 ≤ ∑ i, m i * bil T.Jstar (ξ i) (ξ i)
      + offd (fun i j => m i * m j * ((m i + m j) / 2 * T.C (cs x i j) (cs x i j) 1
          + bil T.Jstar0 (ξ i + ξ j) (T.V 0 (cs x i j))
              + ((∑ l, m l) - m i - m j) * S (cs x i j))) := by
  -- multiply the form at each index `i` by `μ_i` and add over `i`
  have h1 : 0 ≤ ∑ i, m i * (bil T.Jstar (ξ i) (ξ i)
      + 2 * ∑ j, (if i = j then 0 else m j * bil T.Jstar0 (ξ i) (T.V 0 (cs x i j)))
      + ∑ j, ∑ l, (if i = j then 0 else if i = l then 0 else
          m j * m l * T.C (cs x i j) (cs x i l) (cs x j l))) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hm i) (root_form hposB T hT x hx m (ξ i) i)
  set W : ι → ι → ι → ℝ := fun i j l => m i * (m j * m l *
      T.C (cs x i j) (cs x i l) (cs x j l)) with hW
  have h2 : ∑ i, m i * (bil T.Jstar (ξ i) (ξ i)
      + 2 * ∑ j, (if i = j then 0 else m j * bil T.Jstar0 (ξ i) (T.V 0 (cs x i j)))
      + ∑ j, ∑ l, (if i = j then 0 else if i = l then 0 else
          m j * m l * T.C (cs x i j) (cs x i l) (cs x j l)))
      = ∑ i, m i * bil T.Jstar (ξ i) (ξ i)
        + 2 * offd (fun i j => m i * (m j * bil T.Jstar0 (ξ i) (T.V 0 (cs x i j))))
        + (offd (fun i j => W i j j) + dist3 W) := by
    rw [← triple_split, offd_row, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e3 : m i * ∑ j, ∑ l, (if i = j then 0 else if i = l then 0 else
          m j * m l * T.C (cs x i j) (cs x i l) (cs x j l))
        = ∑ j, ∑ l, (if i = j then 0 else if i = l then 0 else W i j l) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [hW]
      split_ifs <;> simp
    rw [← e3]
    ring
  rw [h2] at h1
  -- the triple test, added over the orderings of each triple
  have hmmm : ∀ i j l, 0 ≤ m i * m j * m l := fun i j l => mul_nonneg (mul_nonneg (hm i)
      (hm j)) (hm l)
  set G1 : ι → ι → ι → ℝ := fun i j l => m i * m j * S (cs x i j) * m l with hG1
  have h3 : 3 * dist3 W ≤ 3 * dist3 G1 := by
    have e1 : 3 * dist3 W = dist3 (fun i j l => W i j l + W j i l + W l i j) := by
      have a1 := dist3_swap12 W
      have a2 := dist3_swap23 (fun i j l => W j i l)
      have a3 : dist3 (fun i j l => W i j l + W j i l + W l i j)
          = dist3 W + dist3 (fun i j l => W j i l) + dist3 (fun i j l => W l i j) := by
        rw [← dist3_add, ← dist3_add]
      rw [a3, a2, a1]
      ring
    have e2 : 3 * dist3 G1 = dist3 (fun i j l => G1 i j l + G1 i l j + G1 j l i) := by
      have a1 := dist3_swap23 G1
      have a2 := dist3_swap12 (fun i j l => G1 i l j)
      have a3 : dist3 (fun i j l => G1 i j l + G1 i l j + G1 j l i)
          = dist3 G1 + dist3 (fun i j l => G1 i l j) + dist3 (fun i j l => G1 j l i) := by
        rw [← dist3_add, ← dist3_add]
      rw [a3, a2, a1]
      ring
    rw [e1, e2]
    refine dist3_mono fun i j l hij hil hjl => ?_
    have ht := mul_le_mul_of_nonneg_left (htri i j l hij hil hjl) (hmmm i j l)
    simp only [hW, hG1]
    rw [cs_comm x j i, cs_comm x l i, cs_comm x l j]
    nlinarith [ht]
  have h4 : dist3 G1 = offd (fun i j => m i * m j * (((∑ l, m l) - m i - m j) * S (cs x i j))) := by
    simp only [hG1]
    rw [dist3_last (fun i j => m i * m j * S (cs x i j)) m]
    exact offd_congr fun i j _ => by ring
  -- the terms `2eᵗJ₀q_j`, shared equally between the ordered pairs `(i, j)` and `(j, i)`
  have h5 : 2 * offd (fun i j => m i * (m j * bil T.Jstar0 (ξ i) (T.V 0 (cs x i j))))
      = offd (fun i j => m i * m j * bil T.Jstar0 (ξ i + ξ j) (T.V 0 (cs x i j))) := by
    rw [offd_symm2, ← offd_smul]
    refine offd_congr fun i j _ => ?_
    rw [cs_comm x j i, bil_add_left]
    ring
  have h6 : offd (fun i j => W i j j)
      = offd (fun i j => m i * m j * ((m i + m j) / 2 * T.C (cs x i j) (cs x i j) 1)) := by
    rw [offd_symm2]
    refine offd_congr fun i j _ => ?_
    simp only [hW]
    rw [cs_comm x j i, cs_self hx i, cs_self hx j]
    ring
  have h7 : offd (fun i j => m i * m j * ((m i + m j) / 2 * T.C (cs x i j) (cs x i j) 1
          + bil T.Jstar0 (ξ i + ξ j) (T.V 0 (cs x i j)) + ((∑ l, m l) - m i - m j) * S (cs x i j)))
      = offd (fun i j => m i * m j * ((m i + m j) / 2 * T.C (cs x i j) (cs x i j) 1))
        + offd (fun i j => m i * m j * bil T.Jstar0 (ξ i + ξ j) (T.V 0 (cs x i j)))
        + offd (fun i j => m i * m j * (((∑ l, m l) - m i - m j) * S (cs x i j))) := by
    rw [← offd_add, ← offd_add]
    exact offd_congr fun i j _ => by ring
  rw [h7, ← h4, ← h5, ← h6]
  linarith

end D4Packing.Reduction
