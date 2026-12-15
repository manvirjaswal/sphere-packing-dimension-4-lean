/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Zonal.Blocks
import D4Packing.SliceKernel.ZonalMatrixFacts

/-!
# Vectors of `ℝ⁴` as quaternion matrices

A vector `x` of `ℝ⁴` as the `2 × 2` complex matrix `spin x = (α, β̄; β, −ᾱ)`, with `α = al x`,
`β = be x` the complex coordinates of `Model`. The matrix `prodQ a b = spin(a)ᴴ spin(b)` has trace
`2⟨a,b⟩` and determinant `|a|²|b|²`, and is traceless and anti-Hermitian when `⟨a,b⟩ = 0`. For
orthogonal `a`, `b`, with `lin a b u = a + u b` and `turn a b u = |a|² b − u|b|² a`, the invariants
`skew` and `triple` of these matrices are inner products of turned vectors (`skew_left`,
`skew_right`, `triple_turn`).
-/
noncomputable section
namespace D4Packing.Zonal
open D4Packing.SliceKernel Matrix
open scoped Matrix ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

/-- The quaternion matrix `(α, β̄; β, −ᾱ)` of `x`. -/
def spin (x : R4) : Two := !![al x, conj (be x); be x, -conj (al x)]
/-- `spin(a)ᴴ spin(b)`. -/
def prodQ (a b : R4) : Two := (spin a)ᴴ * spin b

theorem prod_trace (a b : R4) : (prodQ a b).trace = 2 * (dot a b : ℂ) := by
  apply Complex.ext <;>
    simp [prodQ, spin, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_two, al, be, dot, Fin.sum_univ_four, Complex.mul_re, Complex.mul_im] <;> ring

theorem prod_adj (a b : R4) : adj (prodQ a b) = prodQ b a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj, prodQ, spin, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring

theorem spin_det (a : R4) : (spin a).det = -(dot a a : ℂ) := by
  apply Complex.ext <;>
    simp [spin, det_fin_two, al, be, dot, Fin.sum_univ_four,
        Complex.mul_re, Complex.mul_im] <;> ring

theorem prod_det (a b : R4) : (prodQ a b).det = (dot a a : ℂ) * (dot b b : ℂ) := by
  simp [prodQ, det_mul, det_conjTranspose, spin_det]

theorem prod_traceless {a b : R4} (h : dot a b = 0) :
    (prodQ a b) 1 1 = -(prodQ a b) 0 0 := by
  have t := prod_trace a b
  simp [h, Matrix.trace, Fin.sum_univ_two] at t
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact t)

theorem prod_anti {a b : R4} (h : dot a b = 0) :
    (prodQ a b)ᴴ = -prodQ a b := by
  have ha : (prodQ a b)ᴴ = adj (prodQ a b) := by
    rw [prod_adj]
    simp [prodQ]
  rw [ha]
  have t := prod_traceless h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adj, t]

theorem spin_norm (a : R4) : spin a * (spin a)ᴴ = (dot a a : ℂ) • (1 : Two) := by
  ext i j
  apply Complex.ext <;> fin_cases i <;> fin_cases j <;>
    simp [spin, Matrix.mul_apply,  Fin.sum_univ_two,
      Matrix.one_apply, al, be, dot, Fin.sum_univ_four, Complex.mul_re, Complex.mul_im] <;> ring

/-- `a + u b`. -/
def lin (a b : R4) (u : ℝ) : R4 := a + u • b
/-- `|a|² b − u|b|² a`, orthogonal to `a + u b` when `⟨a,b⟩ = 0`. -/
def turn (a b : R4) (u : ℝ) : R4 := dot a a • b - (u * dot b b) • a

theorem spin_lin (a b : R4) (u : ℝ) :
    spin (lin a b u) = spin a + (u:ℂ) • spin b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spin, lin, al, be] <;> ring

theorem spin_turn {a b : R4} (h : dot a b = 0) (u : ℝ) :
    spin (lin a b u) * prodQ a b = spin (turn a b u) := by
  have h' : prodQ a b = -prodQ b a := by
    rw [← neg_eq_iff_eq_neg, ← prod_anti h]
    simp [prodQ]
  have he : spin (turn a b u) =
      (dot a a : ℂ) • spin b - ((u:ℂ) * dot b b) • spin a := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [turn, spin, al, be] <;> ring
  rw [spin_lin, add_mul, Matrix.smul_mul, he]
  have hp (x y : R4) : spin x * prodQ x y = (dot x x : ℂ) • spin y := by
    rw [prodQ, ← mul_assoc, spin_norm, Matrix.smul_mul, one_mul]
  rw [hp, h', mul_neg, hp, smul_neg, smul_smul, sub_eq_add_neg]

theorem prodQ_def (x y : R4) : prodQ x y = (spin x)ᴴ * spin y := rfl

theorem skew_left {a b : R4} (h : dot a b = 0) (u : ℝ) (y : R4) :
    skew (prodQ (lin a b u) y) (prodQ a b) = (dot (turn a b u) y : ℂ) := by
  rw [skew, prod_adj, prodQ_def y, mul_assoc, spin_turn h, ← prodQ_def, prod_trace, dot_comm y]
  ring

theorem skew_right {c d : R4} (h : dot c d = 0) (v : ℝ) (x : R4) :
    skew (prodQ x (lin c d v)) (prodQ c d) = -(dot x (turn c d v) : ℂ) := by
  have e : (prodQ c d) * (spin (lin c d v))ᴴ = -(spin (turn c d v))ᴴ := by
    have hh := congrArg Matrix.conjTranspose (spin_turn h v)
    rw [conjTranspose_mul, prod_anti h, neg_mul] at hh
    exact neg_eq_iff_eq_neg.mp hh
  rw [skew, prod_adj, trace_mul_comm, prodQ_def (lin c d v), ← mul_assoc, e,
      neg_mul, trace_neg, ← prodQ_def, prod_trace, dot_comm (turn c d v)]
  ring

theorem triple_turn {a b c d : R4} (h : dot a b = 0) (k : dot c d = 0) (u v : ℝ) :
    triple (prodQ (lin a b u) (lin c d v)) (prodQ a b) (prodQ c d) =
      (dot (turn a b u) (turn c d v) : ℂ) := by
  have e : (prodQ c d) * (spin (lin c d v))ᴴ = -(spin (turn c d v))ᴴ := by
    have hh := congrArg Matrix.conjTranspose (spin_turn k v)
    rw [conjTranspose_mul, prod_anti k, neg_mul] at hh
    exact neg_eq_iff_eq_neg.mp hh
  rw [triple, prod_adj, trace_mul_comm, prodQ_def (lin c d v), mul_assoc _ (spin (lin a b u)),
      spin_turn h, ← mul_assoc, e, neg_mul, trace_neg, ← prodQ_def, prod_trace,
      dot_comm (turn c d v)]
  ring

end D4Packing.Zonal
