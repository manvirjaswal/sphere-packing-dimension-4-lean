/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.StatementDefs

/-!
# The Legendre polynomials in homogeneous form

`L_k(c, d) = Σ_{j ≤ k} C(k, j)² c^j d^(k − j)`, so that `L_k((x + 1)/2, (x − 1)/2) = P_k(x)`,
satisfies `(k + 2) L_(k+2) = (2k + 3)(c + d) L_(k+1) − (k + 1)(c − d)² L_k` (`Lk_rec`), the
recurrence of the polynomials `H_k` of Section 4.1 with `c + d = z − xy` and
`(c − d)² = (1 − x²)(1 − y²)`.
-/

namespace D4Packing.KernelPSD
open Finset

/-- `Σ_{j ≤ n} a j * c^j * d^(n − j)`. -/
def hom (c d : ℂ) (a : ℕ → ℂ) (n : ℕ) : ℂ := ∑ j ∈ Finset.range (n + 1), a j * c ^ j * d ^ (n - j)

/-- The shift of a sequence of coefficients: `(sh a) 0 = 0`, `(sh a) (j + 1) = a j`. -/
def sh (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | j + 1 => a j

theorem hom_shift (c d : ℂ) (a : ℕ → ℂ) (n : ℕ) : c * hom c d a n = hom c d (sh a) (n + 1) := by
  unfold hom
  rw [Finset.sum_range_succ' _ (n + 1)]
  simp only [sh, zero_mul, add_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : n + 1 - (j + 1) = n - j := by omega
  rw [e, pow_succ]
  ring

theorem hom_d (c d : ℂ) (a : ℕ → ℂ) (n : ℕ) (ha : a (n + 1) = 0) :
    d * hom c d a n = hom c d a (n + 1) := by
  unfold hom
  rw [Finset.sum_range_succ _ (n + 1), ha, zero_mul, zero_mul, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have e : n + 1 - j = (n - j) + 1 := by omega
  rw [e, pow_succ]
  ring

/-- The coefficients `C(k, j)²`. -/
def cf2 (k : ℕ) : ℕ → ℂ := fun j => ((k.choose j : ℂ)) ^ 2

/-- `L_k(c, d) = Σ_{j ≤ k} C(k, j)² c^j d^(k − j)`. -/
def Lk (c d : ℂ) (k : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℂ)) ^ 2 * c ^ j * d ^ (k - j)

theorem Lk_eq_hom (c d : ℂ) (k : ℕ) : Lk c d k = hom c d (cf2 k) k := rfl

theorem core_alg (k j a b e : ℂ) (r1 : b * (j + 1) = a * (k - j))
    (r2 : e * (j + 2) = b * (k - j - 1))
    (hn : k - j ≠ 0) (hj : j + 2 ≠ 0) :
    k * b ^ 2 - a * b - b * e - (k + 2) * a * e = 0 := by
  have E : (k - j) * (j + 2) * (k * b ^ 2 - a * b - b * e - (k + 2) * a * e) = 0 := by
    linear_combination ((j + 2) * b + (k + 2) * e * (j + 2)) * r1
      - ((k - j) * b + (k + 2) * (j + 1) * b) * r2
  exact (mul_eq_zero.mp E).resolve_left (mul_ne_zero hn hj)

/-- With `a = C(k, j)`, `b = C(k, j + 1)`, `e = C(k, j + 2)`: `k b² = ab + be + (k + 2) ae`. -/
theorem choose_core (k j : ℕ) :
    (k : ℂ) * (k.choose (j + 1) : ℂ) ^ 2 - (k.choose j : ℂ) * (k.choose (j + 1) : ℂ)
      - (k.choose (j + 1) : ℂ) * (k.choose (j + 2) : ℂ)
      - ((k : ℂ) + 2) * (k.choose j : ℂ) * (k.choose (j + 2) : ℂ) = 0 := by
  rcases Nat.lt_or_ge j k with h | h
  · have r1 : (k.choose (j + 1) : ℂ) * ((j : ℂ) + 1) = (k.choose j : ℂ) * ((k : ℂ) - (j : ℂ)) := by
      have c : ((k.choose (j + 1) * (j + 1) : ℕ) : ℂ) = ((k.choose j * (k - j) : ℕ) : ℂ) := by
        rw [Nat.choose_succ_right_eq]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h.le] at c
      push_cast at c
      exact c
    have r2 : (k.choose (j + 2) : ℂ) * ((j : ℂ) + 2)
        = (k.choose (j + 1) : ℂ) * ((k : ℂ) - (j : ℂ) - 1) := by
      have c0 : k.choose (j + 2) * (j + 2) = k.choose (j + 1) * (k - (j + 1)) :=
        Nat.choose_succ_right_eq k (j + 1)
      have c : ((k.choose (j + 2) * (j + 2) : ℕ) : ℂ) =
          ((k.choose (j + 1) * (k - (j + 1)) : ℕ) : ℂ) := by
        rw [c0]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (Nat.succ_le_of_lt h)] at c
      push_cast at c
      linear_combination c
    have hn : (k : ℂ) - (j : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Nat.ne_of_gt h))
    have hj : (j : ℂ) + 2 ≠ 0 := by exact_mod_cast (show j + 2 ≠ 0 by omega)
    exact core_alg _ _ _ _ _ r1 r2 hn hj
  · have b0 : k.choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have e0 : k.choose (j + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [b0, e0]
    simp

theorem coef_main (k j : ℕ) :
    ((k : ℂ) + 2) * ((k + 2).choose (j + 2) : ℂ) ^ 2
      = (2 * (k : ℂ) + 3) * (((k + 1).choose (j + 1) : ℂ) ^ 2 + ((k + 1).choose (j + 2) : ℂ) ^ 2)
        - ((k : ℂ) + 1) * ((k.choose j : ℂ) ^ 2 - 2 * (k.choose (j + 1) : ℂ) ^ 2
          + (k.choose (j + 2) : ℂ) ^ 2) := by
  have p1 : (((k + 1).choose (j + 1) : ℕ) : ℂ) = (k.choose j : ℂ) + (k.choose (j + 1) : ℂ) := by
    have h : (k + 1).choose (j + 1) = k.choose j + k.choose (j + 1) := Nat.choose_succ_succ' k j
    rw [h, Nat.cast_add]
  have p2 : (((k + 1).choose (j + 2) : ℕ) : ℂ) =
      (k.choose (j + 1) : ℂ) + (k.choose (j + 2) : ℂ) := by
    have h : (k + 1).choose (j + 2) = k.choose (j + 1) + k.choose (j + 2) :=
      Nat.choose_succ_succ' k (j + 1)
    rw [h, Nat.cast_add]
  have p3 : (((k + 2).choose (j + 2) : ℕ) : ℂ)
      = ((k + 1).choose (j + 1) : ℂ) + ((k + 1).choose (j + 2) : ℂ) := by
    have h : (k + 2).choose (j + 2) = (k + 1).choose (j + 1) + (k + 1).choose (j + 2) :=
      Nat.choose_succ_succ' (k + 1) (j + 1)
    rw [h, Nat.cast_add]
  rw [p3, p1, p2]
  linear_combination (-2 : ℂ) * choose_core k j

/-- The recurrence, coefficient by coefficient. -/
theorem coef (k j : ℕ) :
    ((k : ℂ) + 2) * cf2 (k + 2) j
      = (2 * (k : ℂ) + 3) * (sh (cf2 (k + 1)) j + cf2 (k + 1) j)
        - ((k : ℂ) + 1) * (sh (sh (cf2 k)) j - 2 * sh (cf2 k) j + cf2 k j) := by
  match j with
  | 0 =>
    simp only [sh, cf2, Nat.choose_zero_right]
    push_cast
    ring
  | 1 =>
    simp only [sh, cf2, Nat.choose_zero_right, Nat.choose_one_right]
    push_cast
    ring
  | j + 2 =>
    simp only [sh, cf2]
    exact coef_main k j

/-- The three-term recurrence of `L_k`. -/
theorem Lk_rec (c d : ℂ) (k : ℕ) :
    ((k : ℂ) + 2) * Lk c d (k + 2)
      = (2 * (k : ℂ) + 3) * (c + d) * Lk c d (k + 1) - ((k : ℂ) + 1) * (c - d) ^ 2 * Lk c d k := by
  have z1 : cf2 (k + 1) (k + 1 + 1) = 0 := by
    simp only [cf2, Nat.choose_eq_zero_of_lt (show k + 1 < k + 1 + 1 by omega)]
    simp
  have z2 : cf2 k (k + 1) = 0 := by
    simp only [cf2, Nat.choose_eq_zero_of_lt (show k < k + 1 by omega)]
    simp
  have z3 : cf2 k (k + 1 + 1) = 0 := by
    simp only [cf2, Nat.choose_eq_zero_of_lt (show k < k + 1 + 1 by omega)]
    simp
  have a1 := hom_shift c d (cf2 (k + 1)) (k + 1)
  have a2 := hom_d c d (cf2 (k + 1)) (k + 1) z1
  have b1 := hom_shift c d (cf2 k) k
  have b2 := hom_d c d (cf2 k) k z2
  have b3 := hom_shift c d (sh (cf2 k)) (k + 1)
  have b4 := hom_shift c d (cf2 k) (k + 1)
  have b5 := hom_d c d (cf2 k) (k + 1) z3
  have main : ((k : ℂ) + 2) * hom c d (cf2 (k + 2)) (k + 1 + 1)
      = (2 * (k : ℂ) + 3) * (hom c d (sh (cf2 (k + 1))) (k + 1 + 1) + hom c d (cf2 (k + 1))
          (k + 1 + 1))
        - ((k : ℂ) + 1) * (hom c d (sh (sh (cf2 k))) (k + 1 + 1) - 2 * hom c d (sh (cf2 k))
            (k + 1 + 1)
          + hom c d (cf2 k) (k + 1 + 1)) := by
    unfold hom
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination (c ^ j * d ^ (k + 1 + 1 - j)) * coef k j
  have e0 : Lk c d (k + 2) = hom c d (cf2 (k + 2)) (k + 1 + 1) := rfl
  rw [e0, Lk_eq_hom, Lk_eq_hom]
  linear_combination main - (2 * (k : ℂ) + 3) * (a1 + a2)
    + ((k : ℂ) + 1) * (c * b1 + b3 - 2 * c * b2 - 2 * b4 + d * b2 + b5)

/-- Scaling: `ρ^k Σ_m C(k, m)² a^m b^(k − m) = L_k(ρa, ρb)`. -/
theorem Lk_scale (ρ a b : ℂ) (k : ℕ) :
    ρ ^ k * ∑ m ∈ Finset.range (k + 1), ((k.choose m : ℂ)) ^ 2 * a ^ m * b ^ (k - m)
      = Lk (ρ * a) (ρ * b) k := by
  unfold Lk
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have e : ρ ^ k = ρ ^ m * ρ ^ (k - m) := by
    rw [← pow_add]
    congr 1
    omega
  rw [e, mul_pow, mul_pow]
  ring

end D4Packing.KernelPSD
