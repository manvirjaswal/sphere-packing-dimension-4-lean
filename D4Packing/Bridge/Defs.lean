/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib
import D4Packing.Positivity.Zonal.Final

/-!
# Codes, labelings and the energy of Section 5.1

The definitions of Section 5.1 used in Appendix D: codes at a cap `a`, the polynomial `𝓗`, the
energy `𝓕(W) = Σ_{i<j} 𝓗(x_ij)`, the zonal polynomials `Z_k = U_k/(k+1)` of Section 4.1, the 24
roots of `D₄` scaled to norm `1`, labelings, the squared error `t_σ(W)`, the labeling distance
`d(W)`, and far codes, those with `d(W) > 3/5`. Here `x_ij = ⟨w_i, w_j⟩`, and a labeling is a
permutation `σ` of the 24 indices, sending `w_i` to the root `u_{σ(i)}`.
-/

namespace D4Packing.Bridge
open Finset
noncomputable section

/-- `ℝ⁴` with its Euclidean inner product. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- `𝓗(t) = (4096/81) [(t+1)(t+½)t(t−½)]²` (Section 5.1), which vanishes exactly at the inner
products `−1, −½, 0, ½` of the roots. -/
def hfun (t : ℝ) : ℝ := 4096 / 81 * ((t + 1) * (t + 1 / 2) * t * (t - 1 / 2)) ^ 2

/-- `Z_k = U_k/(k+1)`, `U_k` the Chebyshev polynomial of the second kind (Section 4.1); here
`D4Packing.TwoClass.Uk` is `U_0 = 1`, `U_1 = 2t`, `U_{k+2} = 2t U_{k+1} − U_k`. -/
def Zk (k : ℕ) (t : ℝ) : ℝ := D4Packing.TwoClass.Uk k t / ((k : ℝ) + 1)

/-- A `(4,24,a)` code: a list `W = (w_1, …, w_24)` of unit vectors of `ℝ⁴` with
`x_ij = ⟨w_i, w_j⟩ ≤ a` for `i ≠ j` (Section 5.1). -/
structure IsCode (a : ℝ) (W : Fin 24 → E4) : Prop where
  /-- Every `w_i` is a unit vector. -/
  unit : ∀ i, ‖W i‖ = 1
  /-- `⟨w_i, w_j⟩ ≤ a` for `i ≠ j`. -/
  cap : ∀ i j, i ≠ j → inner ℝ (W i) (W j) ≤ a

/-- `Σ_{i<j} f(i,j)` over the 276 pairs of indices. -/
def psum (f : Fin 24 → Fin 24 → ℝ) : ℝ := ∑ i, ∑ j, if i < j then f i j else 0

/-- `Σ_{i<j} g(x_ij)`, `x_ij = ⟨w_i, w_j⟩`. -/
def pairSum (g : ℝ → ℝ) (W : Fin 24 → E4) : ℝ := psum fun i j => g (inner ℝ (W i) (W j))

/-- The energy `𝓕(W) = Σ_{i<j} 𝓗(x_ij)` (Section 5.1). -/
def Fen (W : Fin 24 → E4) : ℝ := pairSum hfun W

/-- Twice the coordinates of the 24 roots of D₄ scaled to norm 1: indices `0..7` are `±e_c` (index
`2c` is `+e_c`, `2c+1` is `−e_c`); indices `8..23` are `(±½, ±½, ±½, ±½)`, coordinate `c` negative
when bit `c` of `index − 8` is set. -/
def root2 (r : Fin 24) (c : Fin 4) : ℤ :=
  if r.val < 8 then (if r.val / 2 = c.val then (if r.val % 2 = 0 then 2 else -2) else 0)
  else (if (r.val - 8) / 2 ^ c.val % 2 = 0 then 1 else -1)

/-- The roots `u_1, …, u_24` of D₄ scaled to norm 1. -/
def root (r : Fin 24) : E4 := WithLp.toLp 2 fun c => (root2 r c : ℝ) / 2

/-- Two roots are adjacent if their inner product is `1/2`. -/
def Adjacent (r s : Fin 24) : Prop := inner ℝ (root r) (root s) = (1 / 2 : ℝ)

/-- Two roots are opposite if their inner product is `−1`. -/
def Opposite (r s : Fin 24) : Prop := inner ℝ (root r) (root s) = (-1 : ℝ)

/-- The index of `−u_r`. -/
def negIdx (r : Fin 24) : Fin 24 :=
  if h : r.val < 8 then ⟨if r.val % 2 = 0 then r.val + 1 else r.val - 1, by split_ifs <;> omega⟩
  else ⟨31 - r.val, by omega⟩

/-- `O(4)`: the linear isometries of ℝ⁴ onto itself. -/
abbrev O4 := E4 ≃ₗᵢ[ℝ] E4

/-- The error `Σ_i |w_i − Q u_σ(i)|²` of a labeling `σ` (a bijection from the indices to the roots,
given as a permutation of the root indices) in the orientation `Q`. -/
def err (W : Fin 24 → E4) (σ : Equiv.Perm (Fin 24)) (Q : O4) : ℝ :=
  ∑ i, ‖W i - Q (root (σ i))‖ ^ 2

/-- The squared error `t_σ(W) = min_{Q ∈ O(4)} Σ_i |w_i − Q u_σ(i)|²` of a labeling (written as an
infimum; `tsig_attained` shows that it is attained). -/
def tsig (W : Fin 24 → E4) (σ : Equiv.Perm (Fin 24)) : ℝ := ⨅ Q : O4, err W σ Q

/-- `d(W)² = min_σ t_σ(W)`, over the finitely many labelings. -/
def labDistSq (W : Fin 24 → E4) : ℝ := ⨅ σ : Equiv.Perm (Fin 24), tsig W σ

/-- The labeling distance `d(W) = min_σ t_σ(W)^{1/2}`. -/
def labDist (W : Fin 24 → E4) : ℝ := Real.sqrt (labDistSq W)

/-- `W` is far if `d(W) > 3/5` (Section 5.1). -/
def Far (W : Fin 24 → E4) : Prop := 3 / 5 < labDist W

/-! ### Sums over pairs -/

theorem psum_mono {f g : Fin 24 → Fin 24 → ℝ} (h : ∀ i j, i < j → f i j ≤ g i j) :
    psum f ≤ psum g := by
  unfold psum
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split_ifs with hij
  · exact h i j hij
  · exact le_rfl

theorem psum_add (f g : Fin 24 → Fin 24 → ℝ) :
    psum (fun i j => f i j + g i j) = psum f + psum g := by
  unfold psum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem psum_const_mul (c : ℝ) (f : Fin 24 → Fin 24 → ℝ) :
    psum (fun i j => c * f i j) = c * psum f := by
  unfold psum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem psum_sub (f g : Fin 24 → Fin 24 → ℝ) :
    psum (fun i j => f i j - g i j) = psum f - psum g := by
  have h := psum_add f (fun i j => (-1) * g i j)
  rw [psum_const_mul] at h
  have e : (fun i j => f i j - g i j) = fun i j => f i j + (-1) * g i j := by
    funext i j; ring
  rw [e, h]; ring

theorem psum_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Fin 24 → Fin 24 → ℝ) :
    psum (fun i j => ∑ k ∈ s, f k i j) = ∑ k ∈ s, psum (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [psum]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [psum_add, ih]

theorem sum_sum_eq_two_psum (f : Fin 24 → Fin 24 → ℝ) (hf : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j, f i j = 2 * psum f + ∑ i, f i i := by
  have h1 : ∑ i : Fin 24, ∑ j : Fin 24, (if j < i then f i j else 0) = psum f := by
    unfold psum
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hf j i]
  have h2 : ∑ i : Fin 24, ∑ j : Fin 24, (if i = j then f i j else 0) = ∑ i, f i i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have h3 : ∀ i j : Fin 24, f i j = (if i < j then f i j else 0) + (if j < i then f i j else 0)
      + (if i = j then f i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.not_gt, h.ne]
    · simp [h]
    · simp [h, h.not_gt, h.ne']
  calc ∑ i, ∑ j, f i j
      = ∑ i, ∑ j, ((if i < j then f i j else 0) + (if j < i then f i j else 0)
          + (if i = j then f i j else 0)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h3 i j
    _ = 2 * psum f + ∑ i, f i i := by
        simp only [Finset.sum_add_distrib]
        rw [h1, h2]
        unfold psum
        ring

/-- There are 276 pairs. -/
theorem psum_const (c : ℝ) : psum (fun _ _ => c) = 276 * c := by
  have h := sum_sum_eq_two_psum (fun _ _ => c) (fun _ _ => rfl)
  simp at h
  linarith

/-! ### Inner products of unit vectors -/

theorem inner_self_of_unit {x : E4} (hx : ‖x‖ = 1) : inner ℝ x x = (1 : ℝ) := by
  rw [real_inner_self_eq_norm_sq, hx]; norm_num

theorem neg_one_le_inner {x y : E4} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : (-1 : ℝ) ≤ inner ℝ x y := by
  have h := abs_real_inner_le_norm x y
  rw [hx, hy] at h
  have := abs_le.mp h
  linarith [this.1]

/-! ### The squared error and the labeling distance -/

theorem err_nonneg (W : Fin 24 → E4) (σ : Equiv.Perm (Fin 24)) (Q : O4) : 0 ≤ err W σ Q :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem tsig_le_err (W : Fin 24 → E4) (σ : Equiv.Perm (Fin 24)) (Q : O4) : tsig W σ ≤ err W σ Q :=
  ciInf_le ⟨0, by rintro _ ⟨Q, rfl⟩; exact err_nonneg W σ Q⟩ Q

theorem tsig_nonneg (W : Fin 24 → E4) (σ : Equiv.Perm (Fin 24)) : 0 ≤ tsig W σ :=
  le_ciInf fun Q => err_nonneg W σ Q

theorem labDistSq_le_tsig (W : Fin 24 → E4) (σ : Equiv.Perm (Fin 24)) : labDistSq W ≤ tsig W σ :=
  ciInf_le ⟨0, by rintro _ ⟨σ, rfl⟩; exact tsig_nonneg W σ⟩ σ

theorem labDistSq_nonneg (W : Fin 24 → E4) : 0 ≤ labDistSq W :=
  le_ciInf fun σ => tsig_nonneg W σ

/-- If some labeling has error at most `r²` in some orientation, then `d(W) ≤ r`. -/
theorem labDist_le_of_err {W : Fin 24 → E4} {σ : Equiv.Perm (Fin 24)} {Q : O4} {r : ℝ} (hr : 0 ≤ r)
    (h : err W σ Q ≤ r ^ 2) : labDist W ≤ r := by
  unfold labDist
  rw [show r = Real.sqrt (r ^ 2) from (Real.sqrt_sq hr).symm]
  exact Real.sqrt_le_sqrt ((labDistSq_le_tsig W σ).trans ((tsig_le_err W σ Q).trans h))

/-- A far code has `t_σ(W) > 9/25` for every labeling `σ`: the last step of the proof of Lemma D.3,
where `t_σ(W) < 9/25` gives `d(W) ≤ 3/5`. -/
theorem Far.tsig_gt {W : Fin 24 → E4} (hW : Far W) (σ : Equiv.Perm (Fin 24)) :
    9 / 25 < tsig W σ := by
  unfold Far labDist at hW
  have h1 : (3 / 5 : ℝ) = Real.sqrt (9 / 25) := by
    rw [show (9 / 25 : ℝ) = (3 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h1] at hW
  have h2 := (Real.sqrt_lt_sqrt_iff (by norm_num)).mp hW
  exact lt_of_lt_of_le h2 (labDistSq_le_tsig W σ)

end

end D4Packing.Bridge
