/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Zonal.Recurrence

/-!
# Characteristic polynomials of block matrices

For `2 × 2` blocks, the characteristic polynomial of the product of the `4 × 4` matrices
`[P Q; Qᵗ 0]` and `[R S; Sᵗ 0]` (`assemble`, `block_det`), and its coefficients `ca`, `cb`, `cc`,
`N²` when `P`, `R` are the blocks `leftD U z`, `rightD V` of traceless matrices `U`, `V`, in terms
of the invariants `mix`, `skew` and `triple` (`block_quart`).
-/

noncomputable section
namespace D4Packing.Zonal
open Matrix Polynomial
open scoped Matrix
/-- Complex `2 × 2` matrices. -/
abbrev Two := Matrix (Fin 2) (Fin 2) ℂ

/-- The `4 × 4` matrix `[P Q; Qᵗ 0]`. -/
def assemble (P Q : Two) : Mat :=
  !![P 0 0, P 0 1, Q 0 0, Q 0 1;
     P 1 0, P 1 1, Q 1 0, Q 1 1;
     Q 0 0, Q 1 0, 0, 0;
     Q 0 1, Q 1 1, 0, 0]

/-- The adjugate of a `2 × 2` matrix. -/
def adj (A : Two) : Two := !![A 1 1, -A 0 1; -A 1 0, A 0 0]
/-- `t · 1 − adj A`. -/
def flipA (A : Two) (t : ℂ) := scalar (Fin 2) t - adj A
/-- The characteristic polynomial `t² − tr(A) t + det A` of `A`, at `t`. -/
def disc (A : Two) (t : ℂ) := t^2 - A.trace*t + A.det

set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

theorem block_det (P Q R S : Two) (t : ℂ) :
    eval t (assemble P Q * assemble R S).charpoly =
      disc (Q*Sᵀ) t ^ 2 -
        t * (flipA (Q*Sᵀ) t * P * (flipA (Q*Sᵀ) t)ᵀ * R).trace +
        t^2 * P.det * R.det := by
  rw [eval_charpoly, det4]
  simp [disc, flipA, adj, assemble, scalar_apply, diagonal_apply,
    Matrix.mul_apply, Matrix.trace, Fin.sum_univ_four, Fin.sum_univ_two, det_fin_two]
  ring

/-- The block `2z (U₀₁, −U₀₀; −U₀₀, −U₁₀)`. -/
def leftD (U : Two) (z : ℂ) : Two :=
  !![2*z*U 0 1, -2*z*U 0 0; -2*z*U 0 0, -2*z*U 1 0]
/-- The block `2 (−V₁₀, V₀₀; V₀₀, V₀₁)`. -/
def rightD (V : Two) : Two :=
  !![-2*V 1 0, 2*V 0 0; 2*V 0 0, 2*V 0 1]

/-- `−tr(UV)/2`. -/
def mix (U V : Two) := -(U * V).trace / 2
/-- `tr(adj(A) U)/2`. -/
def skew (A U : Two) := ((adj A)*U).trace / 2

/-- `−tr(adj(A) U V)/2`. -/
def triple (A U V : Two) := -((adj A)*U*V).trace / 2

theorem double_trace (A U V : Two) (t z : ℂ) (hu : U 1 1 = - U 0 0) (hv : V 1 1 = - V 0 0) :
    (flipA A t * leftD U z * (flipA A t)ᵀ * rightD V).trace =
      8*z*(mix U V*(t^2-A.det) + (A.trace-2*t)*triple A U V + 2*skew A U*skew A V) := by
  simp [disc, flipA, leftD, rightD, mix, triple, skew, adj, Matrix.trace,
    scalar_apply, diagonal_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
    det_fin_two, hu, hv]
  ring

theorem double_det (U V : Two) (z : ℂ) (hu : U 1 1 = - U 0 0) (hv : V 1 1 = - V 0 0) :
    (leftD U z).det * (rightD V).det = 16*z^2 * U.det * V.det := by
  simp [leftD, rightD, det_fin_two, hu, hv]
  ring

/-- The coefficient `−4s − 8ze` of `x³`. -/
def ca (s z e : ℂ) := -4*s - 8*z*e
/-- The coefficient `4s² + 2N + 16zl + 16z²W` of `x²`. -/
def cb (s z l N W : ℂ) := 4*s^2 + 2*N + 16*z*l + 16*z^2*W
/-- The coefficient `−4sN − 8zrN` of `x`. -/
def cc (s z r N : ℂ) := -4*s*N - 8*z*r*N

theorem block_quart (U V Q S : Two) (z s e r N W p q l : ℂ)
    (hu : U 1 1 = - U 0 0) (hv : V 1 1 = - V 0 0)
    (hs : (Q*Sᵀ).trace = 2*s) (he : mix U V = e)
    (hN : (Q*Sᵀ).det = N) (hW : U.det * V.det = W)
    (hp : skew (Q*Sᵀ) U = p) (hq : skew (Q*Sᵀ) V = -q)
    (hl : triple (Q*Sᵀ) U V = l) (hr : 2*(s*l-p*q) = N*(e+r)) :
    (assemble (leftD U z) Q * assemble (rightD V) S).charpoly =
      quart (ca s z e) (cb s z l N W) (cc s z r N) (N^2) := by
  apply Polynomial.funext
  intro t
  rw [block_det, double_trace _ _ _ _ _ hu hv, mul_assoc (t^2), double_det _ _ _ hu hv,
      disc, hs, he, hN, mul_assoc (16*z^2), hW, hp, hq, hl]
  simp only [quart, eval_add, eval_mul, eval_C, eval_X, eval_pow, ca, cb, cc]
  linear_combination -8*t*z*hr

end D4Packing.Zonal
