/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import Mathlib.Algebra.MvPolynomial.Funext
import D4Packing.Zonal.Weights

/-!
# The generating polynomial of the moments

The divided powers of `polar a b z u` expand in the polynomials `gen h (n−h) i a b` of `Model`,
with the weights `factor n h i · zʰ uⁱ` (`polar_expand`). Hence the moments `mm a b c d z u v n`
are the values at `(z, u, v)` of the polynomial `moments a b c d n` in three variables
(`moments_eval`), whose coefficient of `zʰ uⁱ vʲ` is `entry a b c d n h i j`, that is
`factor n h i · factor n h j · fp(bar (gen h (n−h) i a b), gen h (n−h) j c d)` (`moments_coeff`).
-/
noncomputable section
namespace D4Packing.Zonal
open D4Packing.SliceKernel MvPolynomial Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

/-- `C(n, h) · C(n − h, i) / n!`. -/
def factor (n h i : ℕ) : ℝ := (n.choose h : ℝ) * (n-h).choose i / n.factorial
/-- `factor n h i · zʰ uⁱ`. -/
def weight (n h i : ℕ) (z u : ℝ) := factor n h i * z^h * u^i

theorem polar_expand (a b : R4) (z u : ℝ) (n : ℕ) :
    divided (polar a b z u) n =
      ∑ h ∈ range (n+1), ∑ i ∈ range (n-h+1),
        C (weight n h i z u : ℂ) * gen h (n-h) i a b := by
  unfold divided polar
  rw [vecP_lin, add_comm (vecP a), add_pow, Finset.mul_sum]
  apply sum_congr rfl
  intro h _
  rw [add_pow, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  change _ = C _ * (detP a b ^ h * vecP a ^ (n-h-i) * vecP b ^ i)
  simp only [weight, factor, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_inv, Complex.ofReal_natCast, map_mul, map_pow, map_natCast]
  ring

theorem bar_expand (a b : R4) (z u : ℝ) (n : ℕ) :
    divided (bar (polar a b z u)) n =
      ∑ h ∈ range (n+1), ∑ i ∈ range (n-h+1),
        C (weight n h i z u : ℂ) * bar (gen h (n-h) i a b) := by
  have H := congrArg bar (polar_expand a b z u n)
  simpa only [bar, divided, map_mul, map_pow, map_sum, MvPolynomial.map_C,
    map_inv₀, map_natCast, Complex.conj_ofReal] using H

/-- The coefficient `factor n h i · factor n h j · fp(bar (gen h (n−h) i a b), gen h (n−h) j c d)`
of `zʰ uⁱ vʲ` in the `n`-th moment. -/
def entry (a b c d : R4) (n h i j : ℕ) : ℂ :=
  (factor n h i : ℂ) * factor n h j *
    fp (bar (gen h (n-h) i a b)) (gen h (n-h) j c d)

/-- Complex polynomials in the three variables `z, u, v`. -/
abbrev P3 := MvPolynomial (Fin 3) ℂ
/-- Exponents of monomials in three variables. -/
abbrev E3 := Fin 3 →₀ ℕ
/-- The exponent of `zʰ uⁱ vʲ`. -/
def idx (h i j : ℕ) : E3 := Finsupp.equivFunOnFinite.symm ![h,i,j]
/-- The monomial with exponent `(h, i, j)` and coefficient `v`. -/
def term (h i j : ℕ) (v : ℂ) : P3 := monomial (idx h i j) v
/-- The `n`-th moment as a polynomial in `z, u, v`: `Σ entry a b c d n h i j · zʰ uⁱ vʲ`. -/
def moments (a b c d : R4) (n : ℕ) : P3 :=
  ∑ h ∈ range (n+1), ∑ i ∈ range (n-h+1), ∑ j ∈ range (n-h+1),
    term h i j (entry a b c d n h i j)

theorem eval_term (h i j : ℕ) (w z u v : ℂ) :
    eval ![z,u,v] (term h i j w) = w * z^h * u^i * v^j := by
  rw [term, eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  simp [idx, mul_assoc]

theorem moments_eval (a b c d : R4) (z u v : ℝ) (n : ℕ) :
    eval ![(z:ℂ),(u:ℂ),(v:ℂ)] (moments a b c d n) = mm a b c d z u v n := by
  unfold moments mm moment
  rw [bar_expand, polar_expand, sum_fp, map_sum]
  apply sum_congr rfl
  intro h hh
  rw [sum_fp, map_sum]
  apply sum_congr rfl
  intro i hi
  rw [C_fp, fp_sum, sum_eq_single (s := range (n+1)) h]
  · rw [fp_sum, Finset.mul_sum, map_sum]
    apply sum_congr rfl
    intro j _
    rw [fp_C, eval_term]
    simp only [entry, weight, one_pow, mul_one, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  · intro t ht he
    rw [fp_sum]
    apply sum_eq_zero
    intro j hj
    rw [fp_C, fp_disjoint (bi_gen h _ i (Nat.le_of_lt_succ (mem_range.mp hi)) a b).bar
      (bi_gen t _ j (Nat.le_of_lt_succ (mem_range.mp hj)) c d) (by
        simp only [mem_range] at hh ht
        omega), mul_zero]
  · exact fun e => (e hh).elim

theorem idx_eq {h i j t k l : ℕ} : idx h i j = idx t k l ↔ h=t ∧ i=k ∧ j=l := by
  constructor
  · intro e
    exact ⟨congrArg (fun d : E3 => d 0) e, congrArg (fun d : E3 => d 1) e,
      congrArg (fun d : E3 => d 2) e⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

theorem moments_coeff (a b c d : R4) (n h i j : ℕ) :
    (moments a b c d n).coeff (idx h i j) =
      if h ≤ n ∧ i ≤ n-h ∧ j ≤ n-h then entry a b c d n h i j else 0 := by
  simp only [moments, coeff_sum, term, coeff_monomial, idx_eq, ite_and]
  simp only [← Finset.ite_sum_zero, Finset.sum_ite_eq', mem_range, Nat.lt_succ_iff]

theorem extReal {p q : P3} (h : ∀ z u v : ℝ,
    eval ![(z:ℂ),(u:ℂ),(v:ℂ)] p = eval ![(z:ℂ),(u:ℂ),(v:ℂ)] q) : p = q := by
  apply MvPolynomial.funext_set (fun _ => Set.range Complex.ofReal)
    (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective)
  intro x hx
  obtain ⟨z,hz⟩ := hx 0 (Set.mem_univ _)
  obtain ⟨u,hu⟩ := hx 1 (Set.mem_univ _)
  obtain ⟨v,hv⟩ := hx 2 (Set.mem_univ _)
  have e : x = ![(z:ℂ),(u:ℂ),(v:ℂ)] := by
    funext i
    fin_cases i
    · exact hz.symm
    · exact hu.symm
    · exact hv.symm
  rw [e]
  exact h z u v

end D4Packing.Zonal
