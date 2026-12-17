/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs
import D4Packing.Marked.TwoClass.SmallForms
import D4Packing.Marked.Defs
import D4Packing.Marked.Marked

/-!
# Lemma C.1: the discount form

Lemma C.1 (a) (`lem_discount_a`) and (b) (`lem_discount_b`, and `lemDiscountB` for the statement
`LemDiscountB`). Part (a) rests on `|Z_k| ≤ 1` on `[−1, 1]`, `|Z_k| ≤ γ_k` on `[−0.93, 0.93]`, and
the fact that under (C.1) at most one point `j` has `x_ij < −0.93`. The proof of (b) works with the
numbers that the vectors of the paper's proof produce: the random form is the mean form plus
`Σ_i u_i V_k(r_i, r_i) − Σ_{i,j} u_i u_j V_k(r_i, r_j) Z_k(x_ij)`, and
`2|V_k(r, s)| ≤ V_k(r, r) + V_k(s, s)`.
-/

namespace D4Packing.Marked

open Finset Matrix D4Packing.PackingBounds Real
open scoped Classical

variable {C ι : Type} [Fintype C] [Fintype ι]

/-! ## The polynomials `U_k` and `Z_k` on `[−1, 1]` -/

/-- `U_k(cos θ) sin θ = sin((k + 1)θ)` (with the next value of `k`, for the induction). -/
theorem Uk_sin (θ : ℝ) :
    ∀ k : ℕ, D4Packing.TwoClass.Uk k (cos θ) * sin θ = sin (((k : ℝ) + 1) * θ) ∧
    D4Packing.TwoClass.Uk (k + 1) (cos θ) * sin θ = sin (((k : ℝ) + 2) * θ) := by
  intro k
  induction k with
  | zero =>
    constructor
    · simp [D4Packing.TwoClass.Uk]
    · simp only [D4Packing.TwoClass.Uk, Nat.cast_zero, zero_add]
      rw [Real.sin_two_mul]; ring
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · rw [ih.2]; congr 1; push_cast; ring
    · have h3 : sin ((((k + 1 : ℕ) : ℝ) + 2) * θ)
          = sin (((k : ℝ) + 2) * θ) * cos θ + cos (((k : ℝ) + 2) * θ) * sin θ := by
        rw [← Real.sin_add]; congr 1; push_cast; ring
      have h1 : sin (((k : ℝ) + 1) * θ)
          = sin (((k : ℝ) + 2) * θ) * cos θ - cos (((k : ℝ) + 2) * θ) * sin θ := by
        rw [← Real.sin_sub]; congr 1; ring
      rw [h3]
      simp only [D4Packing.TwoClass.Uk]
      linear_combination 2 * cos θ * ih.2 - ih.1 - h1

theorem abs_sin_nat_mul_le' (θ : ℝ) : ∀ n : ℕ, |sin ((n : ℝ) * θ)| ≤ n * |sin θ| := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have e : ((n + 1 : ℕ) : ℝ) * θ = n * θ + θ := by push_cast; ring
    rw [e, Real.sin_add]
    have c1 := Real.abs_cos_le_one θ
    have c2 := Real.abs_cos_le_one ((n : ℝ) * θ)
    have a1 := abs_nonneg (sin ((n : ℝ) * θ))
    have a2 := abs_nonneg (sin θ)
    calc |sin (n * θ) * cos θ + cos (n * θ) * sin θ|
        ≤ |sin (n * θ) * cos θ| + |cos (n * θ) * sin θ| := abs_add_le _ _
      _ = |sin (n * θ)| * |cos θ| + |cos (n * θ)| * |sin θ| := by rw [abs_mul, abs_mul]
      _ ≤ |sin (n * θ)| + |sin θ| := by nlinarith
      _ ≤ ((n + 1 : ℕ) : ℝ) * |sin θ| := by push_cast; linarith

theorem Uk_neg_one : ∀ k : ℕ, D4Packing.TwoClass.Uk k (-1) = (-1) ^ k * ((k : ℝ) + 1) ∧
    D4Packing.TwoClass.Uk (k + 1) (-1) = (-1) ^ (k + 1) * ((k : ℝ) + 2) := by
  intro k
  induction k with
  | zero => constructor <;> simp [D4Packing.TwoClass.Uk]
  | succ k ih =>
    refine ⟨by rw [ih.2]; push_cast; ring, ?_⟩
    simp only [D4Packing.TwoClass.Uk, ih.1, ih.2]
    push_cast
    ring

theorem abs_Uk_le (k : ℕ) (t : ℝ) (ht : |t| ≤ 1) : |D4Packing.TwoClass.Uk k t| ≤ (k : ℝ) + 1 := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  obtain ⟨ht1, ht2⟩ := abs_le.1 ht
  have hc : cos (arccos t) = t := Real.cos_arccos ht1 ht2
  have hs0 : 0 ≤ sin (arccos t) := Real.sin_arccos t ▸ Real.sqrt_nonneg _
  have h := (Uk_sin (arccos t) k).1
  rw [hc] at h
  rcases hs0.lt_or_eq with hpos | hzero
  · have h2 := abs_sin_nat_mul_le' (arccos t) (k + 1)
    rw [show (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 by push_cast; ring, ← h, abs_mul,
        abs_of_pos hpos] at h2
    exact le_of_mul_le_mul_right h2 hpos
  · have hsq : √(1 - t ^ 2) = 0 := by rw [← Real.sin_arccos]; exact hzero.symm
    have ht2' : 1 - t ^ 2 = 0 := by
      have h0 : (0 : ℝ) ≤ 1 - t ^ 2 := by nlinarith
      exact (Real.sqrt_eq_zero h0).1 hsq
    have : (t - 1) * (t + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h1 | h1
    · have : t = 1 := by linarith
      rw [this, (D4Packing.Engine.Uk_one k).1, abs_of_nonneg hk0]
    · have : t = -1 := by linarith
      rw [this, (Uk_neg_one k).1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg hk0]

theorem abs_Zk_le_one (k : ℕ) (t : ℝ) (ht : |t| ≤ 1) : |D4Packing.Engine.Zk k t| ≤ 1 := by
  have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  unfold D4Packing.Engine.Zk
  rw [abs_div, abs_of_pos hk0, div_le_one hk0]
  exact abs_Uk_le k t ht

theorem γ_le_one (k : ℕ) (hk : 1 ≤ k) : System.γ k ≤ 1 := by
  unfold System.γ
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · have h3 : (3 : ℝ) ≤ k := by
      have : 3 ≤ k := by omega
      exact_mod_cast this
    rw [div_le_one (by positivity)]
    nlinarith

/-- The bound `|Z_k(x)| ≤ γ_k` for `|x| ≤ 0.93` and `k ≥ 1` of the proof of Lemma C.1 (a). -/
theorem abs_Zk_le_γ (k : ℕ) (hk : 1 ≤ k) (t : ℝ) (ht : |t| ≤ 0.93) :
    |D4Packing.Engine.Zk k t| ≤ System.γ k := by
  obtain ⟨ht1, ht2⟩ := abs_le.1 ht
  unfold System.γ
  split_ifs with h1 h2
  · rw [h1, (D4Packing.Engine.Zk_one_two t).1]; exact ht
  · rw [h2, (D4Packing.Engine.Zk_one_two t).2, abs_le]
    constructor <;> nlinarith
  · have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hc : cos (arccos t) = t := Real.cos_arccos (by linarith) (by linarith)
    have hs : (0.3675 : ℝ) ≤ sin (arccos t) := by
      rw [Real.sin_arccos, Real.le_sqrt' (by norm_num)]
      nlinarith
    have h := (Uk_sin (arccos t) k).1
    rw [hc] at h
    have h2' : |D4Packing.TwoClass.Uk k t| * sin (arccos t) ≤ 1 := by
      have : |D4Packing.TwoClass.Uk k t * sin (arccos t)| ≤ 1 := by
          rw [h]; exact Real.abs_sin_le_one _
      rwa [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ sin (arccos t))] at this
    have h3 : |D4Packing.TwoClass.Uk k t| * 0.3675 ≤ 1 := by
        nlinarith [abs_nonneg (D4Packing.TwoClass.Uk k t)]
    unfold D4Packing.Engine.Zk
    rw [abs_div, abs_of_pos hk0, div_le_div_iff₀ hk0 (by positivity)]
    nlinarith [abs_nonneg (D4Packing.TwoClass.Uk k t)]

/-! ## Part (a) -/

omit [Fintype ι] in
/-- The step of the proof of Lemma C.1 (a): under (C.1), at most one point `j` has
`x_ij < −0.93`. -/
theorem far_unique (x : ι → E4) (hx : ∀ i, ‖x i‖ = 1) (hS3 : System.S3 x) (i j l : ι) (hjl : j ≠ l)
    (hj : inner ℝ (x i) (x j) < -0.93) (hl : inner ℝ (x i) (x l) < -0.93) : False := by
  have g := D4Packing.TwoClass.gram3 (x i) (x j) (x l) (hx i) (hx j) (hx l)
  have ha1 := neg_one_le_inner (hx i) (hx j)
  have hb1 := neg_one_le_inner (hx i) (hx l)
  have hc := hS3 j l hjl
  set a := inner ℝ (x i) (x j)
  set b := inner ℝ (x i) (x l)
  set c := inner ℝ (x j) (x l)
  have hc' : c < 0.7131 := by
    have : (1 : ℝ) - 2 / 2.64 ^ 2 < 0.7131 := by norm_num
    linarith
  have ha2 : 0 ≤ 1 - a ^ 2 := by nlinarith
  have ha3 : 1 - a ^ 2 ≤ 0.1351 := by nlinarith
  have hb2 : 0 ≤ 1 - b ^ 2 := by nlinarith
  have hb3 : 1 - b ^ 2 ≤ 0.1351 := by nlinarith
  have hab : 0.8649 < a * b := by nlinarith
  have h1 : (c - a * b) ^ 2 ≤ (1 - a ^ 2) * (1 - b ^ 2) := by
    have : (1 - a ^ 2) * (1 - b ^ 2) - (c - a * b) ^ 2 =
        1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2 := by ring
    linarith
  have h2 : (1 - a ^ 2) * (1 - b ^ 2) ≤ 0.1351 * 0.1351 := mul_le_mul ha3 hb3 hb2 (by norm_num)
  have h3 : 0.1518 < a * b - c := by linarith
  have h4 : 0.1518 * 0.1518 < (a * b - c) * (a * b - c) := by nlinarith
  nlinarith

omit [Fintype ι] in
theorem System.le_hmax (S : System C ι) (r : C) : S.h r ≤ S.hmax := by
  unfold System.hmax
  rw [dite_eq_left ⟨r, Finset.mem_univ r⟩]
  exact Finset.le_sup' S.h (Finset.mem_univ r)

/-- **Lemma C.1 (a).** Suppose that `x_ij ≤ 1 − 2/2.64²` for `i ≠ j` (C.1), and that
`0 ≤ u_i ≤ ū_{r_i}` and `Σ_i u_i = 1`. For every point `i` and every `k ≥ 1`,
`Σ_j u_j |Z_k(x_ij)| ≤ 1 − (1 − γ_k)(1 − ū_{r_i} − max_s ū_s)₊`, the sum running over all `j`,
`j = i` included. (`ū` is `h`.) -/
theorem lem_discount_a (S : System C ι) (k : ℕ) (hk : 1 ≤ k) (x : ι → E4) (hx : ∀ i, ‖x i‖ = 1)
    (hS3 : System.S3 x) (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ S.h (S.cls i)) (hsum : ∑ i, u i = 1)
        (i : ι) :
    ∑ j, u j * |D4Packing.Engine.Zk k (inner ℝ (x i) (x j))|
      ≤ 1 - (1 - System.γ k) * max 0 (1 - S.h (S.cls i) - S.hmax) := by
  set K : ι → ℝ := fun j => D4Packing.Engine.Zk k (inner ℝ (x i) (x j)) with hK
  set J : Finset ι := univ.filter (fun j => inner ℝ (x i) (x j) < -0.93) with hJ
  have hii : inner ℝ (x i) (x i) = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hx i]; norm_num
  have hiJ : i ∉ J := by
    rw [hJ, Finset.mem_filter]; rintro ⟨_, h⟩; rw [hii] at h; norm_num at h
  have hK1 : ∀ j, |K j| ≤ 1 := by
    intro j
    apply abs_Zk_le_one
    have := abs_real_inner_le_norm (x i) (x j)
    rwa [hx i, hx j, one_mul] at this
  have hKγ : ∀ j, j ≠ i → j ∉ J → |K j| ≤ System.γ k := by
    intro j hji hjJ
    apply abs_Zk_le_γ k hk
    have h1 : ¬ inner ℝ (x i) (x j) < -0.93 := fun h =>
        hjJ (by rw [hJ, Finset.mem_filter]; exact ⟨Finset.mem_univ _, h⟩)
    have h2 := hS3 i j (Ne.symm hji)
    have h3 : (1 : ℝ) - 2 / 2.64 ^ 2 ≤ 0.93 := by norm_num
    rw [abs_le]
    exact ⟨by linarith [not_lt.1 h1], by linarith⟩
  have hγ1 := γ_le_one k hk
  have hmax0 : 0 ≤ S.hmax := le_trans (le_trans (hu i).1 (hu i).2) (S.le_hmax _)
  -- the point `j*` with `x_{ij*} < −0.93`, if any, has `u_{j*} ≤ max_s ū_s`
  have hUJ : ∑ j ∈ J, u j ≤ S.hmax := by
    rcases J.eq_empty_or_nonempty with he | ⟨j0, hj0⟩
    · rw [he, Finset.sum_empty]; exact hmax0
    · have hsingle : J = {j0} := by
        rw [Finset.eq_singleton_iff_unique_mem]
        refine ⟨hj0, fun l hl => ?_⟩
        by_contra hne
        rw [hJ, Finset.mem_filter] at hj0 hl
        exact far_unique x hx hS3 i l j0 hne hl.2 hj0.2
      rw [hsingle, Finset.sum_singleton]
      exact le_trans (hu j0).2 (S.le_hmax _)
  set A : Finset ι := insert i J with hA
  have hUA : ∑ j ∈ A, u j = u i + ∑ j ∈ J, u j := Finset.sum_insert hiJ
  have hsplit := Finset.sum_add_sum_compl A (fun j => u j * |K j|)
  have hsplitu := Finset.sum_add_sum_compl A u
  have h1 : ∑ j ∈ A, u j * |K j| ≤ ∑ j ∈ A, u j :=
    Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hu j).1 (hK1 j)
  have h2 : ∑ j ∈ Aᶜ, u j * |K j| ≤ System.γ k * ∑ j ∈ Aᶜ, u j := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hjA : j ∉ A := Finset.mem_compl.1 hj
    have hji : j ≠ i := fun h => hjA (h ▸ Finset.mem_insert_self _ _)
    have hjJ : j ∉ J := fun h => hjA (Finset.mem_insert_of_mem h)
    have := hKγ j hji hjJ
    nlinarith [(hu j).1]
  have hUA1 : ∑ j ∈ A, u j ≤ 1 := by
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => (hu j).1)
  have hmx : max 0 (1 - S.h (S.cls i) - S.hmax) ≤ 1 - ∑ j ∈ A, u j :=
    max_le (by linarith) (by linarith [(hu i).2])
  have hprod : (1 - System.γ k) * max 0 (1 - S.h (S.cls i) - S.hmax)
      ≤ (1 - System.γ k) * (1 - ∑ j ∈ A, u j) := mul_le_mul_of_nonneg_left hmx (by linarith)
  have hAc : ∑ j ∈ Aᶜ, u j = 1 - ∑ j ∈ A, u j := by linarith
  rw [hAc] at h2
  have htot : ∑ j, u j * |K j| ≤ ∑ j ∈ A, u j + System.γ k * (1 - ∑ j ∈ A, u j) := by linarith
  nlinarith

/-! ## Part (b) -/

/-- The bilinear form `aᵗ Q b` of a matrix `Q`. -/
def bf {L : Type} [Fintype L] (Q : Matrix L L ℝ) (a b : L → ℝ) : ℝ := a ⬝ᵥ Q *ᵥ b

section bf
variable {L : Type} [Fintype L] (Q : Matrix L L ℝ)

theorem bf_add_left (a a' b : L → ℝ) : bf Q (a + a') b = bf Q a b + bf Q a' b := by
  simp only [bf, add_dotProduct]
theorem bf_add_right (a b b' : L → ℝ) : bf Q a (b + b') = bf Q a b + bf Q a b' := by
  simp only [bf, mulVec_add, dotProduct_add]
theorem bf_sub_left (a a' b : L → ℝ) : bf Q (a - a') b = bf Q a b - bf Q a' b := by
  simp only [bf, sub_dotProduct]
theorem bf_sub_right (a b b' : L → ℝ) : bf Q a (b - b') = bf Q a b - bf Q a b' := by
  simp only [bf, mulVec_sub, dotProduct_sub]
theorem bf_smul_left (c : ℝ) (a b : L → ℝ) : bf Q (c • a) b = c * bf Q a b := by
  simp only [bf, smul_dotProduct, smul_eq_mul]
theorem bf_smul_right (c : ℝ) (a b : L → ℝ) : bf Q a (c • b) = c * bf Q a b := by
  simp only [bf, mulVec_smul, dotProduct_smul, smul_eq_mul]

theorem bf_sum (a b : L → ℝ) : bf Q a b = ∑ i, ∑ j, a i * Q i j * b j := by
  simp only [bf, dotProduct, mulVec, Finset.mul_sum, mul_assoc]

theorem bf_comm (hQ : Q.PosSemidef) (a b : L → ℝ) : bf Q a b = bf Q b a := by
  rw [bf_sum, bf_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : Q j i = Q i j := by simpa using hQ.1.apply i j
  rw [this]; ring

theorem bf_nonneg (hQ : Q.PosSemidef) (w : L → ℝ) : 0 ≤ bf Q w w := by
  have h := hQ.dotProduct_mulVec_nonneg w
  simpa only [bf, star_trivial] using h

/-- `2|aᵗQb| ≤ aᵗQa + bᵗQb` for a positive semidefinite `Q`, the inequality `2ε_rε_s ≤ ε_r² + ε_s²`
of the proof of Lemma C.1 (b). -/
theorem bf_abs_le (hQ : Q.PosSemidef) (a b : L → ℝ) : |bf Q a b| ≤ (bf Q a a + bf Q b b) / 2 := by
  have h1 := bf_nonneg Q hQ (a + b)
  have h2 := bf_nonneg Q hQ (a - b)
  rw [bf_add_left, bf_add_right, bf_add_right] at h1
  rw [bf_sub_left, bf_sub_right, bf_sub_right] at h2
  have hc := bf_comm Q hQ b a
  rw [abs_le]
  constructor <;> linarith

end bf

theorem sum_ite_left (M : ι) (f : ι → ι → ℝ) :
    ∑ i, ∑ j, (if i = M then f i j else 0) = ∑ j, f M j := by
  rw [Finset.sum_eq_single M]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_univ M) h

theorem sum_ite_right (M : ι) (f : ι → ι → ℝ) :
    ∑ i, ∑ j, (if j = M then f i j else 0) = ∑ i, f i M := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

/-- The identity in the proof of Lemma C.1 (b) between the random form and the mean form, written
with numbers in place of vectors. -/
theorem rand_mean_identity (u : ι → ℝ) (hsum : ∑ i, u i = 1) (a b c e K : ι → ι → ℝ) :
    ∑ M, u M * ∑ i, ∑ j, (a i j + (if i = M then b M j else 0) + (if j = M then c i M else 0)
        + (if i = M then (if j = M then e M M else 0) else 0)) * K i j
      = (∑ i, ∑ j, (a i j + u i * b i j + u j * c i j + u i * u j * e i j) * K i j)
        + ∑ i, u i * (e i i * K i i) - ∑ i, ∑ j, u i * u j * e i j * K i j := by
  have hin : ∀ M, ∑ i, ∑ j, (a i j + (if i = M then b M j else 0) + (if j = M then c i M else 0)
        + (if i = M then (if j = M then e M M else 0) else 0)) * K i j
      = (∑ i, ∑ j, a i j * K i j) + (∑ j, b M j * K M j) +
          (∑ i, c i M * K i M) + e M M * K M M := by
    intro M
    have h0 : ∀ i j, (a i j + (if i = M then b M j else 0) + (if j = M then c i M else 0)
        + (if i = M then (if j = M then e M M else 0) else 0)) * K i j
        = a i j * K i j + (if i = M then b M j * K i j else 0) +
            (if j = M then c i M * K i j else 0)
          + (if i = M then (if j = M then e M M * K i j else 0) else 0) := by
      intro i j; split_ifs <;> ring
    simp only [h0, Finset.sum_add_distrib]
    rw [sum_ite_left M (fun i j => b M j * K i j), sum_ite_right M (fun i j => c i M * K i j),
      sum_ite_left M (fun i j => if j = M then e M M * K i j else 0)]
    simp
  have f1 : ∑ i, ∑ j, (a i j + u i * b i j + u j * c i j + u i * u j * e i j) * K i j
      = (∑ i, ∑ j, a i j * K i j) + (∑ i, ∑ j, u i * b i j * K i j) +
          (∑ i, ∑ j, u j * c i j * K i j)
        + ∑ i, ∑ j, u i * u j * e i j * K i j := by
    simp only [add_mul, Finset.sum_add_distrib]
  have f2 : ∑ i, ∑ j, u i * b i j * K i j = ∑ M, u M * ∑ j, b M j * K M j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have f3 : ∑ i, ∑ j, u j * c i j * K i j = ∑ M, u M * ∑ i, c i M * K i M := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [hin, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hsum, one_mul, f1, f2, f3]
  ring

namespace System

/-- The unit vector `e_{r_i}` of the plain label of the point `i`. -/
noncomputable def Pv (S : System C ι) (i : ι) : S.Lab → ℝ := Pi.single (S.plain (S.cls i)) 1

/-- `e_{r_i′} − e_{r_i}` for a point of a class with `ū_r > 0`, and `0` otherwise. -/
noncomputable def dv (S : System C ι) (i : ι) : S.Lab → ℝ :=
  if hi : 0 < S.h (S.cls i) then Pi.single (S.marked (S.cls i) hi) 1 - Pi.single (S.plain
      (S.cls i)) 1 else 0

omit [Fintype C] [Fintype ι] in
theorem lab_vec (S : System C ι) (M : ι) (hM : 0 < S.h (S.cls M)) (i : ι) :
    (Pi.single (S.lab M hM i) (1 : ℝ) : S.Lab → ℝ) = S.Pv i + if i = M then S.dv M else 0 := by
  by_cases hi : i = M
  · subst hi
    simp only [System.lab, Pv, dv, dite_eq_left hM, ite_true]
    abel
  · simp only [System.lab, Pv, hi, ite_false, add_zero]

omit [Fintype C] [Fintype ι] in
theorem pvec_vec (S : System C ι) (u : ι → ℝ) (i : ι) (hu0 : ¬ 0 < S.h (S.cls i) → u i = 0) :
    S.pvec u i = S.Pv i + u i • S.dv i := by
  funext l
  have e1 : (l = S.plain (S.cls i)) ↔ l.1 = (S.cls i, false) := Subtype.ext_iff
  by_cases hi : 0 < S.h (S.cls i)
  · have e2 : (l = S.marked (S.cls i) hi) ↔ l.1 = (S.cls i, true) := Subtype.ext_iff
    simp only [System.pvec, Pv, dv, dite_eq_left hi, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.sub_apply,
      Pi.single_apply, e1, e2]
    by_cases h1 : l.1 = (S.cls i, false)
    · have h2 : ¬ l.1 = (S.cls i, true) := by rw [h1]; simp
      simp only [ite_eq_left h1, ite_eq_right h2]; ring
    · by_cases h2 : l.1 = (S.cls i, true)
      · simp only [ite_eq_right h1, ite_eq_left h2]; ring
      · simp only [ite_eq_right h1, ite_eq_right h2]; ring
  · simp only [System.pvec, Pv, dv, dite_eq_right hi, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply,
      Pi.single_apply, e1, hu0 hi]
    split_ifs <;> ring

omit [Fintype ι] in
theorem dv_form (S : System C ι) (Q : Matrix S.Lab S.Lab ℝ) (i : ι) (hi : 0 < S.h (S.cls i)) :
    bf Q (S.dv i) (S.dv i) = S.V Q (S.cls i) (S.cls i) hi hi := by
  simp only [dv, dite_eq_left hi]
  rw [bf_sub_left, bf_sub_right, bf_sub_right]
  simp only [bf, single_form, System.V]
  ring

end System

/-- **Lemma C.1 (b).** Suppose (C.1), and that `0 ≤ u_i ≤ ū_{r_i}` and `Σ_i u_i = 1`. Let `k ≥ 1`,
let `Q` and `G_k^rand` be as in Lemma 4.3, put
`V_k(r, s) = Q[r′, s′] − Q[r′, s] − Q[r, s′] + Q[r, s]` (C.2) for classes `r, s` with
`ū_r, ū_s > 0`, and let `0 ≤ δ_{r,k} ≤ (1 − ū_r − max_s ū_s)₊ (1 − γ_k)` for each such class `r`.
Then the discount form `G_k^disc = G_k^rand − Σ_i u_i δ_{r_i,k} V_k(r_i, r_i)` is nonnegative, the
sum running over the points of classes with `ū_r > 0`. (`ū` is `h`.) -/
theorem lem_discount_b (S : System C ι) (k : ℕ) (hk : 1 ≤ k) (Q : Matrix S.Lab S.Lab ℝ)
    (hQ : Q.PosSemidef)
    (δ : C → ℝ) (hδ : S.DiscountOK k δ) (x : ι → E4) (u : ι → ℝ) (hx : ∀ i, ‖x i‖ = 1)
        (hS3 : System.S3 x)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ S.h (S.cls i)) (hsum : ∑ i, u i = 1) : 0 ≤ S.Gdisc k Q δ x u := by
  have hu0 : ∀ i, ¬ 0 < S.h (S.cls i) → u i = 0 := fun i hi =>
    le_antisymm (le_trans (hu i).2 (not_lt.1 hi)) (hu i).1
  set K : ι → ι → ℝ := fun i j => D4Packing.Engine.Zk k (inner ℝ (x i) (x j)) with hK
  set a : ι → ι → ℝ := fun i j => bf Q (S.Pv i) (S.Pv j) with ha
  set b : ι → ι → ℝ := fun i j => bf Q (S.dv i) (S.Pv j) with hb
  set c : ι → ι → ℝ := fun i j => bf Q (S.Pv i) (S.dv j) with hc
  set e : ι → ι → ℝ := fun i j => bf Q (S.dv i) (S.dv j) with he
  have hKii : ∀ i, K i i = 1 := by
    intro i
    simp only [hK]
    rw [real_inner_self_eq_norm_sq, hx i, one_pow, D4Packing.Engine.Zk_one]
  have hKsymm : ∀ i j, K i j = K j i := fun i j => by simp only [hK]; rw [real_inner_comm]
  -- the random form
  have hG1 : S.Grand k Q x u = ∑ M, u M * ∑ i, ∑ j, (a i j + (if i = M then b M j else 0)
      + (if j = M then c i M else 0) + (if i = M then (if j = M then e M M else 0) else 0)) *
          K i j := by
    unfold System.Grand
    refine Finset.sum_congr rfl fun M _ => ?_
    by_cases hM : 0 < S.h (S.cls M)
    · rw [dite_eq_left hM]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rw [← single_form Q, S.lab_vec M hM i, S.lab_vec M hM j]
      simp only [ha, hb, hc, he]
      by_cases hi : i = M <;> by_cases hj : j = M <;>
        simp only [hi, hj, ite_true, ite_false, add_zero, ← bf.eq_1, bf_add_left,
            bf_add_right]; ring
    · rw [dite_eq_right hM, hu0 M hM, zero_mul]
  -- the mean form
  have hG2 : S.Gmean k Q x u
      = ∑ i, ∑ j, (a i j + u i * b i j + u j * c i j + u i * u j * e i j) * K i j := by
    unfold System.Gmean
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [S.pvec_vec u i (hu0 i), S.pvec_vec u j (hu0 j)]
    simp only [ha, hb, hc, he, ← bf.eq_1, bf_add_left, bf_add_right, bf_smul_left, bf_smul_right]
    ring
  -- the discounts
  have hG3 : (∑ i, if hi : 0 <
      S.h (S.cls i) then u i * δ (S.cls i) * S.V Q (S.cls i) (S.cls i) hi hi else 0)
      = ∑ i, u i * δ (S.cls i) * e i i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : 0 < S.h (S.cls i)
    · rw [dite_eq_left hi, ← S.dv_form Q i hi]
    · rw [dite_eq_right hi, hu0 i hi]; ring
  have hmean := (lem_global S k hk Q hQ x hx u (fun i => (hu i).1)).2
  have hid := rand_mean_identity u hsum a b c e K
  have heii : ∀ i, 0 ≤ e i i := fun i => bf_nonneg Q hQ _
  -- the cross term
  set s : ι → ℝ := fun i => ∑ j, u j * |K i j| with hs
  have hX1 : ∑ i, ∑ j, u i * u j * e i j * K i j
      ≤ ∑ i, ∑ j, u i * u j * ((e i i + e j j) / 2) * |K i j| := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have h1 : e i j * K i j ≤ (e i i + e j j) / 2 * |K i j| := by
      calc e i j * K i j ≤ |e i j * K i j| := le_abs_self _
        _ = |e i j| * |K i j| := abs_mul _ _
        _ ≤ (e i i + e j j) / 2 * |K i j| :=
          mul_le_mul_of_nonneg_right (bf_abs_le Q hQ _ _) (abs_nonneg _)
    have h2 : 0 ≤ u i * u j := mul_nonneg (hu i).1 (hu j).1
    calc u i * u j * e i j * K i j = u i * u j * (e i j * K i j) := by ring
      _ ≤ u i * u j * ((e i i + e j j) / 2 * |K i j|) := mul_le_mul_of_nonneg_left h1 h2
      _ = u i * u j * ((e i i + e j j) / 2) * |K i j| := by ring
  have hY1 : ∑ i, ∑ j, u i * u j * e i i * |K i j| = ∑ i, u i * e i i * s i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hs]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hY2 : ∑ i, ∑ j, u i * u j * e j j * |K i j| = ∑ i, u i * e i i * s i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hs]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hKsymm i j]; ring
  have hX2 : ∑ i, ∑ j, u i * u j * ((e i i + e j j) / 2) * |K i j| = ∑ i, u i * e i i * s i := by
    have : ∑ i, ∑ j, u i * u j * ((e i i + e j j) / 2) * |K i j|
        = (∑ i, ∑ j, u i * u j * e i i * |K i j| + ∑ i, ∑ j, u i * u j * e j j * |K i j|) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hY1, hY2]; ring
  have hX3 : ∑ i, u i * e i i * s i ≤ ∑ i, u i * e i i * (1 - δ (S.cls i)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : 0 < S.h (S.cls i)
    · have h1 := lem_discount_a S k hk x hx hS3 u hu hsum i
      have h2 := (hδ (S.cls i) hi).2
      have h3 : s i ≤ 1 - δ (S.cls i) := by simp only [hs, hK]; linarith
      exact mul_le_mul_of_nonneg_left h3 (mul_nonneg (hu i).1 (heii i))
    · rw [hu0 i hi]; simp
  -- assembly
  have hsum1 : ∑ i, u i * (e i i * K i i) = ∑ i, u i * e i i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hKii i, mul_one]
  have hfin : ∑ i, u i * e i i * (1 - δ (S.cls i)) = ∑ i, u i * e i i - ∑ i,
      u i * δ (S.cls i) * e i i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold System.Gdisc
  rw [hG3, hG1, hid, ← hG2, hsum1]
  linarith

/-- The statement `LemDiscountB` of Lemma C.1 (b) holds. -/
theorem lemDiscountB : LemDiscountB := by
  intro C ι _ _ S k hk Q hQ δ hδ x u hx hS3 hu hsum
  exact lem_discount_b S k hk Q hQ δ hδ x u hx hS3 hu hsum

end D4Packing.Marked
